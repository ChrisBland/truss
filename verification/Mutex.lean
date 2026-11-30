import Std.Tactic

namespace Truss.Mutex

abbrev Memory := Nat → UInt64

-- Indices count eight-byte words relative to each region. The context
-- starts with the lock, reference count and immutable predicate pointer.
-- The borrowed staged record starts at scratch word seven and descends.
def sharedWord (field : Nat) : Nat := 3 + field
def stagedWord (field : Nat) : Nat := 7 - field

def stage (width : Nat) (shared scratch : Memory) : Memory :=
  fun address =>
    if address ≤ 7 ∧ 7 - address < width then shared (sharedWord (7 - address))
    else scratch address

def publish (width : Nat) (scratch shared : Memory) : Memory :=
  fun address =>
    if 3 ≤ address ∧ address - 3 < width then scratch (stagedWord (address - 3))
    else shared address

theorem word_layout {width field : Nat} (admitted : width ≤ 7) (inside : field < width) :
    24 ≤ 8 * sharedWord field ∧ 8 * sharedWord field + 8 ≤ 88 ∧
    8 ≤ 8 * stagedWord field ∧ 8 * stagedWord field + 8 ≤ 64 ∧
    8 * stagedWord field = 56 - 8 * field := by
  unfold sharedWord stagedWord
  omega

theorem staged_field {width field : Nat} (admitted : width ≤ 7) (inside : field < width)
    (shared scratch : Memory) :
    stage width shared scratch (stagedWord field) = shared (sharedWord field) := by
  have inverse : 7 - (7 - field) = field := by omega
  have atMost : 7 - field ≤ 7 := by omega
  simp [stage, stagedWord, inverse, atMost, inside]

theorem published_field {width field : Nat} (inside : field < width) (scratch shared : Memory) :
    publish width scratch shared (sharedWord field) = scratch (stagedWord field) := by
  simp [publish, sharedWord, inside]

theorem untouched_scratch (width address : Nat) (shared scratch : Memory)
    (outside : ¬(address ≤ 7 ∧ 7 - address < width)) :
    stage width shared scratch address = scratch address := by
  simp [stage, outside]

theorem untouched_context (width address : Nat) (shared scratch : Memory)
    (outside : ¬(3 ≤ address ∧ address - 3 < width)) :
    publish width scratch shared address = shared address := by
  simp [publish, outside]

theorem copy_round_trip {width : Nat} (admitted : width ≤ 7) (shared scratch : Memory) :
    publish width (stage width shared scratch) shared = shared := by
  funext address
  by_cases inside : 3 ≤ address ∧ address - 3 < width
  · have atField : sharedWord (address - 3) = address := by
      unfold sharedWord
      omega
    rw [← atField]
    rw [published_field inside.2, staged_field admitted inside.2]
  · exact untouched_context width address shared _ inside

inductive Outcome where
  | busy
  | rejected
  | updated
  deriving DecidableEq, Repr

structure Transaction (State : Type) where
  outcome : Outcome
  shared : State
  published : Option State

structure Attempt (State : Type) where
  acquired : Bool
  edit : State → State

-- A successful lock gives the attempt exclusive access through unlock.
-- The updater can change only its staged copy and the predicate reads
-- that copy without changing it. Host visibility orders observations.
def transact (predicate : State → Bool) (before : State) (attempt : Attempt State)
    : Transaction State :=
  if attempt.acquired then
    let candidate := attempt.edit before
    if predicate candidate then ⟨.updated, candidate, some candidate⟩
    else ⟨.rejected, before, none⟩
  else ⟨.busy, before, none⟩

def create (predicate : State → Bool) (allocates : Bool) (candidate : State) : Option State :=
  if predicate candidate && allocates then some candidate else none

theorem initializes_valid (predicate : State → Bool) (allocates : Bool) (candidate : State)
    {installed : State} (created : create predicate allocates candidate = some installed) :
    installed = candidate ∧ predicate installed = true := by
  by_cases accepts : predicate candidate = true
  · cases allocates <;> simp [create, accepts] at created
    subst installed
    simp [accepts]
  · simp [create, Bool.eq_false_iff.mpr accepts] at created

theorem busy_exact (predicate : State → Bool) (before : State) (attempt : Attempt State)
    (busy : attempt.acquired = false) :
    transact predicate before attempt = ⟨.busy, before, none⟩ := by
  simp [transact, busy]

theorem rejection_exact (predicate : State → Bool) (before : State) (attempt : Attempt State)
    (held : attempt.acquired = true) (invalid : predicate (attempt.edit before) = false) :
    transact predicate before attempt = ⟨.rejected, before, none⟩ := by
  simp [transact, held, invalid]

theorem commit_exact (predicate : State → Bool) (before : State) (attempt : Attempt State)
    (held : attempt.acquired = true) (valid : predicate (attempt.edit before) = true) :
    transact predicate before attempt =
      ⟨.updated, attempt.edit before, some (attempt.edit before)⟩ := by
  simp [transact, held, valid]

abbrev WordRecord (width : Nat) := Fin width → UInt64

def sharedRecord (width : Nat) (context : Memory) : WordRecord width :=
  fun field => context (sharedWord field.val)

def stagedRecord (width : Nat) (scratch : Memory) : WordRecord width :=
  fun field => scratch (stagedWord field.val)

theorem stage_view {width : Nat} (admitted : width ≤ 7) (context scratch : Memory) :
    stagedRecord width (stage width context scratch) = sharedRecord width context := by
  funext field
  exact staged_field admitted field.isLt context scratch

theorem publish_view (width : Nat) (scratch context : Memory) :
    sharedRecord width (publish width scratch context) = stagedRecord width scratch := by
  funext field
  exact published_field field.isLt scratch context

def transactMemory (width : Nat) (predicate : WordRecord width → Bool) (context scratch : Memory)
    (attempt : Attempt Memory) : Transaction Memory :=
  if attempt.acquired then
    let edited := attempt.edit (stage width context scratch)
    if predicate (stagedRecord width edited) then
      let committed := publish width edited context
      ⟨.updated, committed, some committed⟩
    else ⟨.rejected, context, none⟩
  else ⟨.busy, context, none⟩

theorem memory_refines_record {width : Nat} (admitted : width ≤ 7)
    (predicate : WordRecord width → Bool) (context scratch : Memory)
    (attempt : Attempt Memory) (edit : WordRecord width → WordRecord width)
    (callback : ∀ candidate, stagedRecord width (attempt.edit candidate) =
      edit (stagedRecord width candidate)) :
    let actual := transactMemory width predicate context scratch attempt
    let abstract := transact predicate (sharedRecord width context) ⟨attempt.acquired, edit⟩
    actual.outcome = abstract.outcome ∧
      sharedRecord width actual.shared = abstract.shared ∧
      actual.published.map (sharedRecord width) = abstract.published := by
  by_cases held : attempt.acquired = true
  · simp only [transactMemory, transact, held, ↓reduceIte, callback, stage_view admitted]
    split <;> simp [publish_view, callback, stage_view admitted]
  · simp [transactMemory, transact, Bool.eq_false_iff.mpr held]

theorem memory_failure_untouched (width : Nat) (predicate : WordRecord width → Bool)
    (context scratch : Memory) (attempt : Attempt Memory)
    (failed : (transactMemory width predicate context scratch attempt).outcome ≠ .updated) :
    (transactMemory width predicate context scratch attempt).shared = context := by
  by_cases held : attempt.acquired = true
  · by_cases accepted : predicate (stagedRecord width (attempt.edit (stage width context scratch))) = true
    · simp [transactMemory, held, accepted] at failed
    · simp [transactMemory, held, Bool.eq_false_iff.mpr accepted]
  · simp [transactMemory, Bool.eq_false_iff.mpr held]

theorem failure_frame (predicate : State → Bool) (before : State) (attempt : Attempt State)
    (failed : (transact predicate before attempt).outcome ≠ .updated) :
    (transact predicate before attempt).shared = before ∧
      (transact predicate before attempt).published = none := by
  by_cases held : attempt.acquired = true
  · by_cases accepted : predicate (attempt.edit before) = true
    · simp [transact, held, accepted] at failed
    · simp [transact, held, Bool.eq_false_iff.mpr accepted]
  · simp [transact, Bool.eq_false_iff.mpr held]

theorem preserves_invariant (predicate : State → Bool) (before : State) (attempt : Attempt State)
    (initial : predicate before = true) :
    predicate (transact predicate before attempt).shared = true := by
  by_cases held : attempt.acquired = true
  · by_cases accepted : predicate (attempt.edit before) = true
    · simp [transact, held, accepted]
    · simp [transact, held, Bool.eq_false_iff.mpr accepted, initial]
  · simp [transact, Bool.eq_false_iff.mpr held, initial]

-- Every lock-consistent ordering of completed attempts is admitted.
-- Busy attempts make no writes even when another thread holds the lock.
def run (predicate : State → Bool) (before : State) (attempts : List (Attempt State)) : State :=
  attempts.foldl (fun shared attempt => (transact predicate shared attempt).shared) before

theorem history_preserves (predicate : State → Bool) (before : State) (attempts : List (Attempt State))
    (initial : predicate before = true) : predicate (run predicate before attempts) = true := by
  induction attempts generalizing before with
  | nil => exact initial
  | cons attempt remaining recur =>
    exact recur _ (preserves_invariant predicate before attempt initial)

theorem initialized_history (predicate : State → Bool) (allocates : Bool) (candidate shared : State)
    (created : create predicate allocates candidate = some shared) (attempts : List (Attempt State)) :
    predicate (run predicate shared attempts) = true :=
  history_preserves predicate shared attempts (initializes_valid predicate allocates candidate created).2

example : run (fun pair : Nat × Nat => pair.1 ≤ pair.2) (2, 4)
    [⟨true, fun _ => (5, 8)⟩, ⟨true, fun _ => (14, 12)⟩, ⟨false, fun _ => (0, 77)⟩] = (5, 8) :=
  rfl

end Truss.Mutex
