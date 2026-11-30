import Std.Tactic

namespace Truss.Spsc

def slot (capacity generation : Nat) : Nat :=
  generation % (capacity + 1)

theorem slot_next (capacity index : Nat) :
    slot capacity (index + 1) =
      if slot capacity index + 1 = capacity + 1 then 0 else slot capacity index + 1 := by
  have bounded : index % (capacity + 1) < capacity + 1 := Nat.mod_lt _ (by omega)
  unfold slot
  rw [← Nat.mod_add_mod]
  split <;> rename_i h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

-- Across any window shorter than the ring, equal physical indices identify
-- the same generation, even when the window crosses index zero.
theorem slot_eq_in_window {capacity older newer : Nat}
    (ordered : older ≤ newer) (within : newer < older + capacity + 1) :
    slot capacity older = slot capacity newer ↔ older = newer := by
  constructor
  · intro indices
    have distance := Nat.sub_mod_eq_zero_of_mod_eq indices.symm
    rw [Nat.mod_eq_of_lt (by omega : newer - older < capacity + 1)] at distance
    omega
  · intro same
    rw [same]

theorem full_guard {capacity seenHead tail : Nat} (ordered : seenHead ≤ tail)
    (bounded : tail ≤ seenHead + capacity) :
    slot capacity (tail + 1) = slot capacity seenHead ↔ tail = seenHead + capacity := by
  by_cases full : tail = seenHead + capacity
  · simp [full, slot, Nat.add_assoc]
  · have within : tail + 1 < seenHead + capacity + 1 := by omega
    have different : seenHead ≠ tail + 1 := by omega
    simp [eq_comm (a := slot capacity (tail + 1)),
      slot_eq_in_window (by omega : seenHead ≤ tail + 1) within, full, different]

-- The linked adapter's descriptor is a 32-byte header followed by
-- capacity + 1 slots of the approved stride.
def mappedExtent (capacity stride : Nat) : Nat :=
  32 + (capacity + 1) * stride

def slotOffset (capacity stride generation : Nat) : Nat :=
  32 + slot capacity generation * stride

theorem allocation_limit (capacity stride : Nat)
    (admitted : capacity < (9223372036854775807 - 32) / stride) :
    mappedExtent capacity stride ≤ 9223372036854775807 := by
  have extent := Nat.mul_le_mul_right stride
    (by omega : capacity + 1 ≤ (9223372036854775807 - 32) / stride)
  have bounded := Nat.div_mul_le_self (9223372036854775807 - 32) stride
  unfold mappedExtent
  omega

theorem slot_fits (capacity stride generation : Nat) :
    slotOffset capacity stride generation + stride ≤ mappedExtent capacity stride := by
  have bounded : slot capacity generation < capacity + 1 := Nat.mod_lt _ (by omega)
  have bytes := Nat.mul_le_mul_right stride (by omega : slot capacity generation + 1 ≤ capacity + 1)
  simp [Nat.add_mul] at bytes
  simp only [slotOffset, mappedExtent, Nat.add_mul]
  omega

-- Scalar slots use one access of their scalar byte width. Aggregates
-- use one eight-byte access for each ABI word, including owner words.
theorem payload_part_fits (capacity generation words accessBytes : Nat) {part : Nat}
    (within : part < words) :
    let base := slotOffset capacity (words * accessBytes) generation
    let start := base + part * accessBytes
    32 ≤ start ∧
      start + accessBytes ≤ base + words * accessBytes ∧
      start + accessBytes ≤ mappedExtent capacity (words * accessBytes) := by
  have partEnd := Nat.mul_le_mul_right accessBytes (by omega : part + 1 ≤ words)
  simp [Nat.add_mul] at partEnd
  have whole := slot_fits capacity (words * accessBytes) generation
  have header : 32 ≤ slotOffset capacity (words * accessBytes) generation := by
    simp [slotOffset]
  dsimp
  omega

theorem distinct_slot_ranges {capacity first second : Nat} (stride : Nat)
    (different : slot capacity first ≠ slot capacity second) :
    slotOffset capacity stride first + stride ≤ slotOffset capacity stride second ∨
      slotOffset capacity stride second + stride ≤ slotOffset capacity stride first := by
  by_cases left : slot capacity first < slot capacity second
  · left
    have before := Nat.mul_le_mul_right stride
      (by omega : slot capacity first + 1 ≤ slot capacity second)
    simpa [slotOffset, Nat.add_mul, Nat.add_assoc] using Nat.add_le_add_left before 32
  · right
    have before := Nat.mul_le_mul_right stride
      (by omega : slot capacity second + 1 ≤ slot capacity first)
    simpa [slotOffset, Nat.add_mul, Nat.add_assoc] using Nat.add_le_add_left before 32

inductive Producer (Owner : Type) where
  | idle
  | admitted (owner : Owner)
  | written (owner : Owner)
  deriving DecidableEq

def Producer.owners : Producer Owner → List Owner
  | .idle => []
  | .admitted owner | .written owner => [owner]

inductive Consumer (Owner : Type) where
  | idle
  | testing (observedClose : Bool)
  | copied (owner : Owner)
  deriving DecidableEq

structure State (Owner : Type) where
  offered : List Owner := []
  published : List Owner := []
  received : List Owner := []
  pending : List Owner := []
  rejected : List Owner := []
  producer : Producer Owner := .idle
  consumer : Consumer Owner := .idle
  observedHead : Nat := 0
  observedTail : Nat := 0
  senderClosed : Bool := false
  receiverClosing : Bool := false
  sawReceiverClose : Bool := false
  sawSenderClose : Bool := false
  reclaimed : Bool := false

def initial : State Owner := {}

def State.head (state : State Owner) : Nat := state.received.length

def State.tail (state : State Owner) : Nat := state.head + state.pending.length

-- A staged write belongs to the ring slot rather than to a second owner.
-- A dequeue copy makes no new owner before releasing the head.
def State.inventory (state : State Owner) : List Owner :=
  state.received ++ state.pending ++ state.rejected ++ state.producer.owners

inductive Event (Owner : Type) where
  | offer (owner : Owner)
  | sendClosed (owner : Owner)
  | writePayload (observedHead : Nat)
  | sendFull (owner : Owner) (observedHead : Nat)
  | publishTail (owner : Owner)
  | closeSender
  | requestClose
  | beginReceive (observedClose : Bool)
  | empty (observedClose : Bool) (observedTail : Nat)
  | copyPayload (owner : Owner) (observedTail : Nat)
  | publishHead (owner : Owner)
  | receiverBusy
  | reclaim
  deriving DecidableEq

-- Observations are monotone in the respective atomic modification orders.
-- A tail read after acquiring sender close sees its final publication.
def ObservesHead (state : State Owner) (seen : Nat) : Prop :=
  state.observedHead ≤ seen ∧ seen ≤ state.head

def ObservesTail (state : State Owner) (closed : Bool) (seen : Nat) : Prop :=
  state.observedTail ≤ seen ∧ seen ≤ state.tail ∧ (closed = true → seen = state.tail)

-- Event payloads use offer occurrences. The same external payload can be
-- offered again after return, with a new occurrence in the history.
inductive Move (capacity : Nat) : State Owner → Event Owner → State Owner → Prop where
  | offer {state owner}
      (idle : state.producer = .idle) (openSender : state.senderClosed = false)
      (openObserved : state.sawReceiverClose = false) :
      Move capacity state (.offer owner)
        { state with offered := state.offered ++ [owner], producer := .admitted owner }
  | sendClosed {state owner}
      (idle : state.producer = .idle) (openSender : state.senderClosed = false)
      (requested : state.receiverClosing = true) :
      Move capacity state (.sendClosed owner)
        { state with
          offered := state.offered ++ [owner]
          rejected := state.rejected ++ [owner]
          sawReceiverClose := true }
  | writePayload {state owner seen}
      (admitted : state.producer = .admitted owner) (observed : ObservesHead state seen)
      (spare : slot capacity (state.tail + 1) ≠ slot capacity seen) :
      Move capacity state (.writePayload seen)
        { state with producer := .written owner, observedHead := seen }
  | sendFull {state owner seen}
      (admitted : state.producer = .admitted owner) (observed : ObservesHead state seen)
      (full : slot capacity (state.tail + 1) = slot capacity seen) :
      Move capacity state (.sendFull owner seen)
        { state with producer := .idle, observedHead := seen, rejected := state.rejected ++ [owner] }
  | publishTail {state owner} (staged : state.producer = .written owner) :
      Move capacity state (.publishTail owner)
        { state with
          producer := .idle
          pending := state.pending ++ [owner]
          published := state.published ++ [owner] }
  | closeSender {state} (idle : state.producer = .idle) (openSender : state.senderClosed = false) :
      Move capacity state .closeSender { state with senderClosed := true }
  | requestClose {state} (idle : state.consumer = .idle)
      (openReceiver : state.receiverClosing = false) :
      Move capacity state .requestClose { state with receiverClosing := true }
  | beginReceive {state closed} (idle : state.consumer = .idle)
      (closedSeen : closed = true → state.senderClosed = true)
      (coherent : state.sawSenderClose = true → closed = true) :
      Move capacity state (.beginReceive closed)
        { state with consumer := .testing closed, sawSenderClose := closed }
  | empty {state closed seen}
      (testing : state.consumer = .testing closed) (observed : ObservesTail state closed seen)
      (emptyIndex : slot capacity state.head = slot capacity seen) :
      Move capacity state (.empty closed seen)
        { state with consumer := .idle, observedTail := seen }
  | copyPayload {state closed seen owner rest}
      (testing : state.consumer = .testing closed) (observed : ObservesTail state closed seen)
      (nonemptyIndex : slot capacity state.head ≠ slot capacity seen)
      (payload : state.pending = owner :: rest) :
      Move capacity state (.copyPayload owner seen)
        { state with consumer := .copied owner, observedTail := seen }
  | publishHead {state owner rest}
      (copied : state.consumer = .copied owner) (payload : state.pending = owner :: rest) :
      Move capacity state (.publishHead owner)
        { state with consumer := .idle, pending := rest, received := state.received ++ [owner] }
  | receiverBusy {state} (idle : state.consumer = .idle)
      (unready : state.sawSenderClose = false ∨ slot capacity state.head ≠ slot capacity state.tail) :
      Move capacity state .receiverBusy state
  | reclaim {state} (idle : state.consumer = .idle) (closed : state.senderClosed = true)
      (emptyIndex : slot capacity state.head = slot capacity state.tail) :
      Move capacity state .reclaim { state with reclaimed := true, sawSenderClose := true }

def Step (capacity : Nat) (before : State Owner) (event : Event Owner) (after : State Owner) : Prop :=
  before.reclaimed = false ∧ Move capacity before event after

structure Valid (capacity : Nat) (state : State Owner) : Prop where
  producerObservation : state.observedHead ≤ state.head
  consumerFloor : state.head ≤ state.observedTail
  consumerObservation : state.observedTail ≤ state.tail
  capacityFromSeen : state.tail ≤ state.observedHead + capacity
  stagedFits : ∀ owner, state.producer = .written owner → state.tail < state.observedHead + capacity
  copyIsHead : ∀ owner, state.consumer = .copied owner →
    (∃ rest, state.pending = owner :: rest) ∧ state.head < state.observedTail
  senderDone : state.senderClosed = true → state.producer = .idle
  closesObserved : state.sawSenderClose = true → state.senderClosed = true
  receiverCloseObserved : state.sawReceiverClose = true → state.receiverClosing = true
  closedTest : state.consumer = .testing true → state.sawSenderClose = true
  fifo : state.published = state.received ++ state.pending
  owners : state.offered.Perm state.inventory
  reclaimedSound : state.reclaimed = true →
    state.senderClosed = true ∧ state.producer = .idle ∧ state.consumer = .idle ∧ state.pending = []

theorem valid_initial (capacity : Nat) : Valid capacity (initial : State Owner) := by
  constructor <;> simp [initial, State.head, State.tail, State.inventory, Producer.owners]

theorem Valid.occupancy {state : State Owner} {capacity : Nat} (valid : Valid capacity state) :
    state.pending.length ≤ capacity := by
  have producers := valid.producerObservation
  have bounded := valid.capacityFromSeen
  unfold State.tail at bounded
  omega

theorem Valid.zero_capacity {state : State Owner} (valid : Valid 0 state) :
    state.pending = [] ∧ ∀ owner, state.producer ≠ .written owner := by
  refine ⟨List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero valid.occupancy), ?_⟩
  intro owner staged
  have observed := valid.producerObservation
  have space := valid.stagedFits owner staged
  unfold State.tail at space
  omega

theorem Valid.empty_guard {state : State Owner} {capacity seen : Nat}
    (valid : Valid capacity state) (lower : state.head ≤ seen) (upper : seen ≤ state.tail) :
    slot capacity state.head = slot capacity seen ↔ state.head = seen := by
  have bounded := valid.occupancy
  unfold State.tail at upper
  exact slot_eq_in_window lower (by omega)

theorem Valid.closed_empty {state : State Owner} {capacity seen : Nat}
    (valid : Valid capacity state) (observation : ObservesTail state true seen)
    (emptyIndex : slot capacity state.head = slot capacity seen) :
    state.pending = [] := by
  have lower := Nat.le_trans valid.consumerFloor observation.1
  have equal := (valid.empty_guard lower observation.2.1).mp emptyIndex
  rw [observation.2.2 rfl, State.tail] at equal
  apply List.length_eq_zero_iff.mp
  omega

def Resident (state : State Owner) (generation : Nat) (owner : Owner) : Prop :=
  (∃ offset, generation = state.head + offset ∧ state.pending[offset]? = some owner) ∨
    (generation = state.tail ∧ state.producer = .written owner)

theorem Resident.bounds {state : State Owner} {generation : Nat} {owner : Owner}
    (resident : Resident state generation owner) :
    state.head ≤ generation ∧ generation ≤ state.tail := by
  rcases resident with ⟨offset, index, element⟩ | ⟨position, _⟩
  · have bound := (List.getElem?_eq_some_iff.mp element).1
    unfold State.tail
    omega
  · subst generation
    exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩

theorem Resident.owner_unique {state : State Owner} {generation : Nat} {left right : Owner}
    (first : Resident state generation left) (second : Resident state generation right) :
    left = right := by
  rcases first with ⟨i, firstIndex, firstEntry⟩ | ⟨firstIndex, firstEntry⟩ <;>
    rcases second with ⟨j, secondIndex, secondEntry⟩ | ⟨secondIndex, secondEntry⟩
  · have equal : i = j := by omega
    subst j
    exact Option.some.inj (firstEntry.symm.trans secondEntry)
  · have inRange := (List.getElem?_eq_some_iff.mp firstEntry).1
    unfold State.tail at secondIndex
    omega
  · have inRange := (List.getElem?_eq_some_iff.mp secondEntry).1
    unfold State.tail at firstIndex
    omega
  · exact Producer.written.inj (firstEntry.symm.trans secondEntry)

theorem Valid.resident_slot_unique {capacity : Nat} {state : State Owner} (valid : Valid capacity state)
    {first second : Nat} {left right : Owner}
    (firstResident : Resident state first left) (secondResident : Resident state second right)
    (sameSlot : slot capacity first = slot capacity second) :
    first = second ∧ left = right := by
  obtain ⟨firstLower, firstUpper⟩ := firstResident.bounds
  obtain ⟨secondLower, secondUpper⟩ := secondResident.bounds
  have room := valid.occupancy
  unfold State.tail at firstUpper secondUpper
  have same : first = second := by
    rcases Nat.le_total first second with forward | backward
    · exact (slot_eq_in_window forward (by omega)).mp sameSlot
    · exact ((slot_eq_in_window backward (by omega)).mp sameSlot.symm).symm
  subst second
  exact ⟨rfl, firstResident.owner_unique secondResident⟩

theorem Valid.write_avoids_resident {capacity : Nat} {state : State Owner} (valid : Valid capacity state)
    {offered owner : Owner} (admitted : state.producer = .admitted offered)
    {generation : Nat} (resident : Resident state generation owner) :
    slot capacity generation ≠ slot capacity state.tail := by
  intro sameSlot
  rcases resident with ⟨offset, position, element⟩ | ⟨_, staged⟩
  · have bounded := valid.occupancy
    have inRange := (List.getElem?_eq_some_iff.mp element).1
    unfold State.tail at sameSlot
    have equal := (slot_eq_in_window (by omega) (by omega)).mp sameSlot
    omega
  · simp [admitted] at staged

theorem Valid.copy_reads_head {capacity seen : Nat} {state : State Owner} {closed : Bool}
    (valid : Valid capacity state) (observation : ObservesTail state closed seen)
    (nonemptyIndex : slot capacity state.head ≠ slot capacity seen) :
    ∃ owner rest, state.pending = owner :: rest ∧ Resident state state.head owner := by
  cases contents : state.pending with
  | nil =>
    have tail : state.tail = state.head := by simp [State.tail, contents]
    have atHead : seen = state.head := Nat.le_antisymm (tail ▸ observation.2.1)
      (Nat.le_trans valid.consumerFloor observation.1)
    exact False.elim (nonemptyIndex (congrArg (slot capacity) atHead.symm))
  | cons owner rest =>
    exact ⟨owner, rest, rfl, Or.inl ⟨0, by simp, by simp [contents]⟩⟩

private theorem valid_fifo_move {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (step : Move capacity before event after)
    (previous : before.published = before.received ++ before.pending) :
    after.published = after.received ++ after.pending := by
  cases step <;> simp_all [List.append_assoc]

private theorem valid_owners_move {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (step : Move capacity before event after) (previous : before.offered.Perm before.inventory) :
    after.offered.Perm after.inventory := by
  cases step with
  | offer idle _ _ =>
    simpa [State.inventory, Producer.owners, idle, List.append_assoc] using previous.append_right [_]
  | sendClosed idle _ _ =>
    simpa [State.inventory, Producer.owners, idle, List.append_assoc] using previous.append_right [_]
  | writePayload admitted _ _ =>
    simpa [State.inventory, Producer.owners, admitted] using previous
  | sendFull admitted _ _ =>
    simpa [State.inventory, Producer.owners, admitted, List.append_assoc] using previous
  | @publishTail owner staged =>
    have moveValue : (before.inventory).Perm
        (before.received ++ (before.pending ++ [owner]) ++ before.rejected) := by
      have swap : (before.rejected ++ [owner]).Perm ([owner] ++ before.rejected) := List.perm_append_comm
      simpa [State.inventory, Producer.owners, staged, List.append_assoc] using
        (swap.append_left before.pending).append_left before.received
    simpa [State.inventory, Producer.owners] using previous.trans moveValue
  | publishHead _ payload =>
    simpa [State.inventory, payload, List.append_assoc] using previous
  | closeSender | requestClose | beginReceive | empty | copyPayload | receiverBusy | reclaim => exact previous

theorem valid_step {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (valid : Valid capacity before) (step : Step capacity before event after) :
    Valid capacity after := by
  obtain ⟨live, move⟩ := step
  have fifo := valid_fifo_move move valid.fifo
  have owners := valid_owners_move move valid.owners
  obtain ⟨seenHead, floor, seenTail, bound, room, copied, closed, closeSeen,
    requestSeen, testClosed, _, _, _⟩ := valid
  cases move <;> constructor <;> simp_all [State.head, State.tail, ObservesHead, ObservesTail]
  all_goals try omega
  case writePayload.stagedFits =>
    rename_i observation spare
    apply Nat.lt_of_le_of_ne (Nat.le_trans bound (Nat.add_le_add_right observation.1 capacity))
    intro equal
    exact spare ((full_guard (by omega) (by omega)).mpr equal)
  case publishTail.copyIsHead =>
    intro value valueWasCopy
    obtain ⟨⟨rest, old⟩, _⟩ := copied value valueWasCopy
    rw [old]
    exact ⟨_, rfl⟩
  case copyPayload.copyIsHead =>
    rename_i observation nonempty _
    apply Nat.lt_of_le_of_ne (Nat.le_trans floor observation.1)
    exact fun equal => nonempty (congrArg (slot capacity) equal)
  case publishHead.stagedFits =>
    intro owner staged
    have earlier := room owner staged
    omega
  case reclaim.reclaimedSound =>
    rename_i emptyIndex
    have same := (slot_eq_in_window (Nat.le_add_right before.received.length before.pending.length)
      (by omega)).mp emptyIndex
    exact List.length_eq_zero_iff.mp (by omega)

def Event.offeredOwner : Event Owner → Option Owner
  | .offer owner | .sendClosed owner => some owner
  | _ => none

def Event.publishedOwner : Event Owner → Option Owner
  | .publishTail owner => some owner
  | _ => none

def Event.receivedOwner : Event Owner → Option Owner
  | .publishHead owner => some owner
  | _ => none

def Event.rejectedOwner : Event Owner → Option Owner
  | .sendFull owner _ | .sendClosed owner => some owner
  | _ => none

def Event.isReclaim : Event Owner → Bool
  | .reclaim => true
  | _ => false

theorem Step.reclaim_flag {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (step : Step capacity before event after) : after.reclaimed = event.isReclaim := by
  obtain ⟨live, move⟩ := step
  cases move <;> simp [live, Event.isReclaim]

theorem Step.no_after_reclaim {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (reclaimed : before.reclaimed = true) : ¬Step capacity before event after := by
  intro step
  exact Bool.noConfusion (reclaimed.symm.trans step.1)

theorem reclaim_enabled (capacity : Nat) (state : State Owner)
    (live : state.reclaimed = false) (closed : state.senderClosed = true)
    (idle : state.consumer = .idle) (drained : state.pending = []) :
    Step capacity state .reclaim { state with reclaimed := true, sawSenderClose := true } :=
  ⟨live, .reclaim idle closed (by simp [State.tail, drained])⟩

inductive Run (capacity : Nat) : State Owner → List (Event Owner) → State Owner → Prop where
  | refl (state) : Run capacity state [] state
  | step {start before after events event} (previous : Run capacity start events before)
      (next : Step capacity before event after) : Run capacity start (events ++ [event]) after

theorem Run.trans {capacity : Nat} {start middle final : State Owner} {earlier later : List (Event Owner)}
    (first : Run capacity start earlier middle) (second : Run capacity middle later final) :
    Run capacity start (earlier ++ later) final := by
  induction second with
  | refl => simpa using first
  | step _ next composed =>
    simpa only [List.append_assoc] using Run.step composed next

theorem Run.valid {capacity : Nat} {start final : State Owner} {events : List (Event Owner)}
    (run : Run capacity start events final) (initially : Valid capacity start) : Valid capacity final := by
  induction run with
  | refl => exact initially
  | step _ next before => exact valid_step before next

private theorem Step.logs {capacity : Nat} {before after : State Owner} {event : Event Owner}
    (step : Step capacity before event after) :
    after.offered = before.offered ++ event.offeredOwner.toList ∧
    after.published = before.published ++ event.publishedOwner.toList ∧
    after.received = before.received ++ event.receivedOwner.toList ∧
    after.rejected = before.rejected ++ event.rejectedOwner.toList := by
  cases step.2 <;> simp [Event.offeredOwner, Event.publishedOwner, Event.receivedOwner, Event.rejectedOwner]

theorem Run.logs {capacity : Nat} {start final : State Owner} {events : List (Event Owner)}
    (run : Run capacity start events final) :
    final.offered = start.offered ++ events.filterMap Event.offeredOwner ∧
    final.published = start.published ++ events.filterMap Event.publishedOwner ∧
    final.received = start.received ++ events.filterMap Event.receivedOwner ∧
    final.rejected = start.rejected ++ events.filterMap Event.rejectedOwner := by
  induction run with
  | refl => simp
  | step _ next previous =>
    obtain ⟨oldOffers, oldPublications, oldReceives, oldRejections⟩ := previous
    obtain ⟨offers, publications, receives, rejections⟩ := next.logs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [offers, oldOffers, List.filterMap_append, List.append_assoc]
      rfl
    · rw [publications, oldPublications, List.filterMap_append, List.append_assoc]
      rfl
    · rw [receives, oldReceives, List.filterMap_append, List.append_assoc]
      rfl
    · rw [rejections, oldRejections, List.filterMap_append, List.append_assoc]
      rfl

theorem Run.reclamation_count {capacity : Nat} {start final : State Owner} {events : List (Event Owner)}
    (run : Run capacity start events final) :
    events.countP Event.isReclaim + (if start.reclaimed then 1 else 0) =
      (if final.reclaimed then 1 else 0) := by
  induction run with
  | refl => simp
  | step _ next previous =>
    simp only [next.1, Bool.false_eq_true, ↓reduceIte] at previous
    simp only [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, next.reclaim_flag]
    rw [Nat.add_right_comm, previous, Nat.zero_add]

abbrev History (capacity : Nat) (events : List (Event Owner)) (state : State Owner) :=
  Run capacity initial events state

theorem History.native_send_full {capacity seen : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) (observed : ObservesHead state seen) :
    slot capacity (state.tail + 1) = slot capacity seen ↔ state.tail = seen + capacity := by
  have bounded := (history.valid (valid_initial capacity)).capacityFromSeen
  have aboveHead : state.head ≤ state.tail := by simp [State.tail]
  exact full_guard (by have := observed.2; omega) (by have := observed.1; omega)

theorem History.native_receive_empty {capacity seen : Nat} {events : List (Event Owner)} {state : State Owner}
    {closed : Bool} (history : History capacity events state) (observed : ObservesTail state closed seen) :
    slot capacity state.head = slot capacity seen ↔ state.head = seen := by
  have valid := history.valid (valid_initial capacity)
  exact valid.empty_guard (Nat.le_trans valid.consumerFloor observed.1) observed.2.1

theorem History.native_closed_empty {capacity seen : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) (observed : ObservesTail state true seen) :
    slot capacity state.head = slot capacity seen ↔ state.pending = [] := by
  constructor
  · exact (history.valid (valid_initial capacity)).closed_empty observed
  · intro drained
    simp [observed.2.2 rfl, State.tail, drained]

theorem History.resident_payloads_disjoint {capacity first second : Nat}
    {events : List (Event Owner)} {state : State Owner} {a b : Owner}
    (history : History capacity events state) (stride : Nat)
    (earlier : Resident state first a) (later : Resident state second b) (separate : first ≠ second) :
    slotOffset capacity stride first + stride ≤ slotOffset capacity stride second ∨
      slotOffset capacity stride second + stride ≤ slotOffset capacity stride first := by
  apply distinct_slot_ranges stride
  intro overlap
  exact separate ((history.valid (valid_initial capacity)).resident_slot_unique earlier later overlap).1

theorem History.delivery_order {capacity : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) :
    events.filterMap Event.publishedOwner = events.filterMap Event.receivedOwner ++ state.pending := by
  have valid := history.valid (valid_initial capacity)
  obtain ⟨_, published, received, _⟩ := history.logs
  simpa [initial, published, received] using valid.fifo

theorem History.conservation {capacity : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) :
    (events.filterMap Event.offeredOwner).Perm
      (events.filterMap Event.receivedOwner ++ state.pending ++
        events.filterMap Event.rejectedOwner ++ state.producer.owners) := by
  have valid := history.valid (valid_initial capacity)
  obtain ⟨offered, _, received, rejected⟩ := history.logs
  simpa [State.inventory, initial, offered, received, rejected] using valid.owners

theorem History.unique_owner_tokens {capacity : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) (distinct : (events.filterMap Event.offeredOwner).Nodup) :
    (events.filterMap Event.receivedOwner ++ state.pending ++
      events.filterMap Event.rejectedOwner ++ state.producer.owners).Nodup :=
  history.conservation.nodup distinct

theorem History.reclamation {capacity : Nat} {events : List (Event Owner)} {state : State Owner}
    (history : History capacity events state) :
    events.countP Event.isReclaim = (if state.reclaimed then 1 else 0) ∧
      (state.reclaimed = true →
        state.senderClosed = true ∧ state.pending = [] ∧
          state.producer = .idle ∧ state.consumer = .idle) := by
  refine ⟨by simpa [initial] using history.reclamation_count, ?_⟩
  intro reclaimed
  obtain ⟨closed, producer, consumer, drained⟩ := (history.valid (valid_initial capacity)).reclaimedSound reclaimed
  exact ⟨closed, drained, producer, consumer⟩

private theorem drain_with_count (capacity count : Nat) (state : State Owner)
    (valid : Valid capacity state) (live : state.reclaimed = false)
    (closed : state.senderClosed = true) (idle : state.consumer = .idle)
    (distance : state.pending.length = count) :
    ∃ events final, Run capacity state events final ∧ final.reclaimed = true ∧
      final.received = state.published := by
  induction count generalizing state with
  | zero =>
    have drained := List.length_eq_zero_iff.mp distance
    refine ⟨[.reclaim], { state with reclaimed := true, sawSenderClose := true },
      Run.step (Run.refl state) (reclaim_enabled capacity state live closed idle drained), rfl, ?_⟩
    simpa [drained] using valid.fifo.symm
  | succ count ih =>
    cases payload : state.pending with
    | nil => simp [payload] at distance
    | cons owner rest =>
      let testing := { state with consumer := .testing true, sawSenderClose := true }
      let copied := { testing with consumer := .copied owner, observedTail := state.tail }
      let advanced := { copied with
        consumer := .idle
        pending := rest
        received := state.received ++ [owner] }
      have begin : Step capacity state (.beginReceive true) testing :=
        ⟨live, .beginReceive idle (fun _ => closed) (fun _ => rfl)⟩
      have observation : ObservesTail testing true state.tail :=
        ⟨valid.consumerObservation, Nat.le_refl _, fun _ => rfl⟩
      have pendingNonempty : state.head ≠ state.tail := by
        simp [State.tail, payload]
      have distinctIndices : slot capacity testing.head ≠ slot capacity state.tail :=
        fun equal => pendingNonempty ((valid.empty_guard (Nat.le_add_right _ _) (Nat.le_refl _)).mp equal)
      have copy : Step capacity testing (.copyPayload owner state.tail) copied :=
        ⟨live, .copyPayload rfl observation distinctIndices payload⟩
      have take : Step capacity copied (.publishHead owner) advanced :=
        ⟨live, .publishHead rfl payload⟩
      have took : Run capacity state [.beginReceive true, .copyPayload owner state.tail, .publishHead owner]
          advanced :=
        Run.step (Run.step (Run.step (Run.refl state) begin) copy) take
      have closer : advanced.pending.length = count := by
        simpa [advanced, payload] using distance
      obtain ⟨events, final, drained, reclaimed, allReceived⟩ :=
        ih advanced (took.valid valid) live closed rfl closer
      exact ⟨_, final, took.trans drained, reclaimed, allReceived⟩

-- This is a permitted finite schedule. It does not assume that the runtime
-- eventually schedules any particular thread.
theorem drain_then_reclaim (capacity : Nat) (state : State Owner)
    (valid : Valid capacity state) (live : state.reclaimed = false)
    (closed : state.senderClosed = true) (idle : state.consumer = .idle) :
    ∃ events final, Run capacity state events final ∧ final.reclaimed = true ∧
      final.received = state.published ∧ events.countP Event.isReclaim = 1 := by
  obtain ⟨events, final, run, reclaimed, delivered⟩ :=
    drain_with_count capacity state.pending.length state valid live closed idle rfl
  exact ⟨events, final, run, reclaimed, delivered,
    by simpa [live, reclaimed] using run.reclamation_count⟩

-- With one usable cell, the second publication wraps to physical index zero.
-- The close request between its payload write and publication leaves it drainable.
example :
    ∃ state : State Nat,
      History 1 [.offer 10, .writePayload 0, .publishTail 10, .beginReceive false,
        .copyPayload 10 1, .publishHead 10, .offer 20, .writePayload 1, .requestClose,
        .publishTail 20, .closeSender] state ∧
      slot 1 state.tail = 0 ∧
      ∃ events final, Run 1 state events final ∧ final.received = [10, 20] ∧
        final.reclaimed = true ∧ events.countP Event.isReclaim = 1 := by
  let start : State Nat := initial
  let offerOne := { start with offered := [10], producer := .admitted 10 }
  let writeOne := { offerOne with producer := .written 10 }
  let sendOne := { writeOne with producer := .idle, pending := [10], published := [10] }
  let testOne := { sendOne with consumer := .testing false }
  let copyOne := { testOne with consumer := .copied 10, observedTail := 1 }
  let takeOne := { copyOne with consumer := .idle, pending := [], received := [10] }
  let offerTwo := { takeOne with offered := [10, 20], producer := .admitted 20 }
  let writeTwo := { offerTwo with producer := .written 20, observedHead := 1 }
  let request := { writeTwo with receiverClosing := true }
  let sendTwo := { request with producer := .idle, pending := [20], published := [10, 20] }
  let close := { sendTwo with senderClosed := true }
  have offered : Step 1 start (.offer 10) offerOne := ⟨rfl, .offer rfl rfl rfl⟩
  have written : Step 1 offerOne (.writePayload 0) writeOne :=
    ⟨rfl, .writePayload rfl ⟨by decide, by decide⟩ (by decide)⟩
  have sent : Step 1 writeOne (.publishTail 10) sendOne := ⟨rfl, .publishTail rfl⟩
  have tested : Step 1 sendOne (.beginReceive false) testOne :=
    ⟨rfl, .beginReceive rfl (by decide) (by decide)⟩
  have copied : Step 1 testOne (.copyPayload 10 1) copyOne :=
    ⟨rfl, .copyPayload rfl ⟨by decide, by decide, by decide⟩ (by decide) rfl⟩
  have received : Step 1 copyOne (.publishHead 10) takeOne := ⟨rfl, .publishHead rfl rfl⟩
  have second : Step 1 takeOne (.offer 20) offerTwo := ⟨rfl, .offer rfl rfl rfl⟩
  have staged : Step 1 offerTwo (.writePayload 1) writeTwo :=
    ⟨rfl, .writePayload rfl ⟨by decide, by decide⟩ (by decide)⟩
  have requested : Step 1 writeTwo .requestClose request := ⟨rfl, .requestClose rfl rfl⟩
  have wrapped : Step 1 request (.publishTail 20) sendTwo := ⟨rfl, .publishTail rfl⟩
  have closed : Step 1 sendTwo .closeSender close := ⟨rfl, .closeSender rfl rfl⟩
  have firstSent := (((Run.refl (capacity := 1) start).step offered).step written).step sent
  have firstReceived := ((firstSent.step tested).step copied).step received
  have secondStaged := (firstReceived.step second).step staged
  have history := ((secondStaged.step requested).step wrapped).step closed
  refine ⟨close, history, ?_, ?_⟩
  · change slot 1 2 = 0
    decide
  · obtain ⟨events, final, schedule, reclaimed, delivered, once⟩ :=
      drain_then_reclaim 1 close (history.valid (valid_initial 1)) rfl rfl rfl
    exact ⟨events, final, schedule, delivered, reclaimed, once⟩

end Truss.Spsc
