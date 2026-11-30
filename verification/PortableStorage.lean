import Std.Tactic

namespace Truss.PortableStorage

/-! This model starts with decoded, well-typed storage operations on exclusive
owners. It checks source rules and their composition for returning primitives.
Native admission has separate premises for access widths, alignment, and live
disjoint backing mappings. Decoder, checker, and native correspondence are
outside this model. -/

structure Layout where
  stride : Nat
  positive : 0 < stride
  mapLimit : Nat

def Layout.bytes (layout : Layout) (capacity : Nat) : Nat := capacity * layout.stride

theorem concrete_capacity_guard (layout : Layout) (capacity : Nat) :
    capacity ≤ layout.mapLimit / layout.stride ↔ layout.bytes capacity ≤ layout.mapLimit :=
  Nat.le_div_iff_mul_le layout.positive

theorem byte_request_identity (layout : Layout) {left right : Nat} :
    layout.bytes left = layout.bytes right ↔ left = right := by
  constructor
  · intro same
    apply Nat.mul_left_cancel layout.positive
    simpa [Layout.bytes, Nat.mul_comm] using same
  · intro same
    rw [same]

theorem slot_fits {layout : Layout} {capacity index : Nat} (inBounds : index < capacity)
    (admitted : layout.bytes capacity ≤ layout.mapLimit) :
    layout.bytes index + layout.stride ≤ layout.bytes capacity ∧
    layout.bytes index + layout.stride ≤ layout.mapLimit := by
  have bytes := Nat.mul_le_mul_right layout.stride (by omega : index + 1 ≤ capacity)
  have within : layout.bytes index + layout.stride ≤ layout.bytes capacity := by
    simpa [Layout.bytes, Nat.add_mul] using bytes
  exact ⟨within, Nat.le_trans within admitted⟩

-- Tokens identify logical allocation owners. The zero-capacity owner still
-- has an identity, even though no backing allocation is required.
structure Heap where
  next : Nat
  live : Nat → Prop

def Heap.Valid (heap : Heap) : Prop := ∀ token, heap.live token → token < heap.next

def Heap.mint (heap : Heap) : Heap :=
  ⟨heap.next + 1, fun token => token = heap.next ∨ heap.live token⟩

def Heap.retire (heap : Heap) (released : Nat) : Heap :=
  ⟨heap.next, fun token => heap.live token ∧ token ≠ released⟩

theorem Heap.fresh {heap : Heap} (valid : heap.Valid) : ¬ heap.live heap.next := by
  intro live
  exact (Nat.lt_irrefl _) (valid _ live)

theorem Heap.mint_valid {heap : Heap} (valid : heap.Valid) : heap.mint.Valid := by
  intro token live
  change token = heap.next ∨ heap.live token at live
  rcases live with rfl | retained
  · exact Nat.lt_succ_self _
  · exact Nat.lt_trans (valid _ retained) (Nat.lt_succ_self _)

theorem Heap.retire_valid {heap : Heap} (valid : heap.Valid) (released : Nat) :
    (heap.retire released).Valid := by
  intro token live
  exact valid token live.1

-- Element values here denote exact initialized values, including the identity
-- of each resource moved with a value. Layout is a type index. Contents and
-- owner tokens are independent of their later register and byte layouts.
structure Storage (Element : Type u) (layout : Layout) where
  token : Nat
  capacity : Nat
  initialized : List Element

def Storage.Valid (heap : Heap) (storage : Storage Element layout) : Prop :=
  heap.live storage.token ∧ storage.initialized.length ≤ storage.capacity ∧
    layout.bytes storage.capacity ≤ layout.mapLimit

inductive HostMapping where
  | mapped
  | unavailable

inductive AllocationError where
  | sizeOverflow
  | outOfMemory

-- The request is carried by a rejected primitive step, independently of the
-- runtime error tag. A program can construct an error tag on another branch.
structure Rejection where
  reason : AllocationError
  requestedBytes : Nat

inductive AllocationResult (Element : Type u) (layout : Layout) where
  | allocated (owner : Storage Element layout)
  | rejected (failure : Rejection)

def allocate (Element : Type u) (layout : Layout) (capacity : Nat) (host : HostMapping)
    (heap : Heap) : Heap × AllocationResult Element layout :=
  let requested := layout.bytes capacity
  if capacity = 0 then (heap.mint, .allocated ⟨heap.next, 0, []⟩)
  else if layout.mapLimit < requested then
    (heap, .rejected ⟨.sizeOverflow, requested⟩)
  else
    match host with
    | .mapped => (heap.mint, .allocated ⟨heap.next, capacity, []⟩)
    | .unavailable => (heap, .rejected ⟨.outOfMemory, requested⟩)

-- The decoded forwarding rule returns the allocation result for the same
-- formal element, layout and capacity. The fresh-generation premise is on
-- the input ledger. The host observation is relevant only to admitted,
-- nonzero requests. In particular zero succeeds for either observation.
def AllocationClaim (layout : Layout) (capacity : Nat) (host : HostMapping) (before : Heap)
    (result : Heap × AllocationResult Element layout) : Prop :=
  match result with
  | (after, .allocated owner) =>
      after = before.mint ∧ after.Valid ∧ owner.token = before.next ∧ ¬ before.live owner.token ∧
        owner.Valid after ∧ owner.initialized = [] ∧ owner.capacity = capacity ∧
        (capacity = 0 ∨ host = .mapped)
  | (after, .rejected failure) =>
      after = before ∧ failure.requestedBytes = layout.bytes capacity ∧
        match failure.reason with
        | .sizeOverflow => layout.mapLimit < layout.bytes capacity
        | .outOfMemory =>
            host = .unavailable ∧ 0 < layout.bytes capacity ∧ layout.bytes capacity ≤ layout.mapLimit

theorem allocation_forwarding (Element : Type u) (layout : Layout) (capacity : Nat)
    (host : HostMapping) {heap : Heap} (valid : heap.Valid) :
    AllocationClaim layout capacity host heap (allocate Element layout capacity host heap) := by
  have fresh := Heap.fresh valid
  have minted := Heap.mint_valid valid
  by_cases zero : capacity = 0
  · subst capacity
    simp only [allocate, AllocationClaim]
    exact ⟨rfl, minted, rfl, fresh, ⟨Or.inl rfl, Nat.zero_le _, by simp [Layout.bytes]⟩, rfl, rfl,
      Or.inl True.intro⟩
  · by_cases overflow : layout.mapLimit < layout.bytes capacity
    · simp [allocate, AllocationClaim, zero, overflow]
    · have admitted := Nat.le_of_not_gt overflow
      have positive := Nat.mul_pos (Nat.pos_of_ne_zero zero) layout.positive
      cases host with
      | mapped =>
        rw [show allocate Element layout capacity .mapped heap =
          (heap.mint, .allocated ⟨heap.next, capacity, []⟩) by simp [allocate, zero, overflow]]
        exact ⟨rfl, minted, rfl, fresh, ⟨Or.inl rfl, Nat.zero_le _, admitted⟩, rfl, rfl, Or.inr rfl⟩
      | unavailable =>
        simp [allocate, AllocationClaim, zero, overflow, admitted,
          show 0 < layout.bytes capacity from positive]

theorem zero_allocation (Element : Type u) (layout : Layout) (heap : Heap) (host : HostMapping) :
    allocate Element layout 0 host heap = (heap.mint, .allocated ⟨heap.next, 0, []⟩) := by
  simp [allocate]

theorem allocation_failure_frame {heap after : Heap} {original : Storage Element layout}
    {capacity : Nat} {host : HostMapping} {failure : Rejection} (valid : heap.Valid)
    (owned : original.Valid heap)
    (rejected : allocate Element layout capacity host heap = (after, .rejected failure)) :
    after = heap ∧ original.Valid after ∧ failure.requestedBytes = layout.bytes capacity := by
  have claim := allocation_forwarding Element layout capacity host valid
  rw [rejected] at claim
  have unchanged := claim.1
  exact ⟨unchanged, unchanged.symm ▸ owned, claim.2.1⟩

inductive TransferResult (Element : Type u) (layout : Layout) where
  | moved (source destination : Storage Element layout)
  | noSpace (source destination : Storage Element layout)

def transferInitialized (source destination : Storage Element layout) : TransferResult Element layout :=
  if destination.initialized.length + source.initialized.length ≤ destination.capacity then
    .moved { source with initialized := [] }
      { destination with initialized := destination.initialized ++ source.initialized }
  else .noSpace source destination

-- Callers must hold two distinct live allocation tokens. Movement keeps the
-- full initialized sequence in destination order, with no extra live value
-- left in the source. The heap ledger itself is unchanged.
theorem transfer_sound {heap : Heap} {source destination : Storage Element layout}
    (sourceValid : source.Valid heap) (destinationValid : destination.Valid heap)
    (distinct : source.token ≠ destination.token) :
    match transferInitialized source destination with
    | .moved src dst =>
        src.Valid heap ∧ dst.Valid heap ∧ src.token = source.token ∧
          dst.token = destination.token ∧ src.token ≠ dst.token ∧
          src.capacity = source.capacity ∧ dst.capacity = destination.capacity ∧
          src.initialized = [] ∧ dst.initialized = destination.initialized ++ source.initialized ∧
          dst.initialized ++ src.initialized = destination.initialized ++ source.initialized
    | .noSpace src dst =>
        src = source ∧ dst = destination ∧
          destination.capacity < destination.initialized.length + source.initialized.length := by
  by_cases fits : destination.initialized.length + source.initialized.length ≤ destination.capacity
  · simp [transferInitialized, fits, Storage.Valid, sourceValid.1, sourceValid.2.2,
      destinationValid.1, destinationValid.2.2, distinct]
  · simp [transferInitialized, fits, Nat.lt_of_not_ge fits]

inductive InitializeResult (Element : Type u) (layout : Layout) where
  | stored (owner : Storage Element layout)
  | full (owner : Storage Element layout) (returned : Element)

def tryInitializeNext (owner : Storage Element layout) (incoming : Element) :
    InitializeResult Element layout :=
  if owner.initialized.length < owner.capacity then
    .stored { owner with initialized := owner.initialized ++ [incoming] }
  else .full owner incoming

-- The incoming value is a separate owned occurrence before this rule.
-- A successful append places it at the old length. A full result returns
-- that same value and leaves the allocation and every live slot intact.
theorem initialize_sound {heap : Heap} {owner : Storage Element layout} (valid : owner.Valid heap)
    (incoming : Element) :
    match tryInitializeNext owner incoming with
    | .stored next =>
        next.Valid heap ∧ next.token = owner.token ∧ next.capacity = owner.capacity ∧
          next.initialized = owner.initialized ++ [incoming] ∧
          next.initialized[owner.initialized.length]? = some incoming
    | .full retained returned =>
        retained = owner ∧ returned = incoming ∧ owner.initialized.length = owner.capacity := by
  by_cases spare : owner.initialized.length < owner.capacity
  · simp [tryInitializeNext, spare, Storage.Valid, valid.1, valid.2.2, Nat.succ_le_of_lt spare]
  · have exactCapacity := Nat.le_antisymm valid.2.1 (Nat.le_of_not_gt spare)
    simp [tryInitializeNext, exactCapacity]

-- A returning release of an empty owner consumes only its allocation token.
-- Nothing is unmapped by this source rule on the nonempty branch.
def releaseEmpty (heap : Heap) (owner : Storage Element layout) : Heap × Option (Storage Element layout) :=
  if owner.initialized.isEmpty then (heap.retire owner.token, none)
  else (heap, some owner)

theorem release_sound {heap : Heap} {owner : Storage Element layout} (valid : heap.Valid)
    (owned : owner.Valid heap) :
    match releaseEmpty heap owner with
    | (after, none) =>
        after.Valid ∧ owner.initialized = [] ∧ heap.live owner.token ∧ ¬ after.live owner.token ∧
          ∀ token, token ≠ owner.token → (after.live token ↔ heap.live token)
    | (after, some retained) => after = heap ∧ retained = owner ∧ owner.initialized ≠ [] := by
  cases state : owner.initialized with
  | nil =>
    rw [show releaseEmpty heap owner = (heap.retire owner.token, none) by simp [releaseEmpty, state]]
    exact ⟨Heap.retire_valid valid _, rfl, owned.1, (fun live => live.2 rfl),
      fun _ different => ⟨And.left, fun live => ⟨live, different⟩⟩⟩
  | cons first rest => simp [releaseEmpty, state]

-- The composition used after acquiring a replacement: transfer into the
-- live empty destination, then release only the drained source. The result
-- still owns the replacement and its complete original-order element prefix.
-- This theorem makes no statement about the provider's code or termination.
theorem transfer_then_release {heap : Heap} {source destination : Storage Element layout}
    (valid : heap.Valid) (sourceValid : source.Valid heap) (destinationValid : destination.Valid heap)
    (distinct : source.token ≠ destination.token)
    (empty : destination.initialized = []) (fits : source.initialized.length ≤ destination.capacity) :
    ∃ drained moved,
      transferInitialized source destination = .moved drained moved ∧
        releaseEmpty heap drained = (heap.retire source.token, none) ∧
        heap.live source.token ∧ ¬ (heap.retire source.token).live source.token ∧
        (heap.retire source.token).Valid ∧ moved.Valid (heap.retire source.token) ∧
        moved.initialized = source.initialized ∧ moved.capacity = destination.capacity := by
  let drained : Storage Element layout := { source with initialized := [] }
  let moved : Storage Element layout := { destination with initialized := source.initialized }
  refine ⟨drained, moved, ?_, rfl, sourceValid.1, (fun live => live.2 rfl),
    Heap.retire_valid valid _, ?_, rfl, rfl⟩
  · simp [transferInitialized, drained, moved, empty, fits]
  · exact ⟨⟨destinationValid.1, distinct.symm⟩, fits, destinationValid.2.2⟩

theorem allocate_then_move {heap after : Heap} {original replacement : Storage Element layout}
    {capacity : Nat} {host : HostMapping} (valid : heap.Valid) (owned : original.Valid heap)
    (fits : original.initialized.length ≤ capacity)
    (allocated : allocate Element layout capacity host heap = (after, .allocated replacement)) :
    ∃ drained moved,
      transferInitialized original replacement = .moved drained moved ∧
        releaseEmpty after drained = (after.retire original.token, none) ∧
        moved.Valid (after.retire original.token) ∧ moved.initialized = original.initialized ∧
        moved.capacity = capacity := by
  have claim := allocation_forwarding Element layout capacity host valid
  rw [allocated] at claim
  rcases claim with ⟨minted, afterValid, _, fresh, replacementValid, empty, requested, _⟩
  have retained : original.Valid after := by
    rw [minted]
    exact ⟨Or.inr owned.1, owned.2⟩
  have distinct : original.token ≠ replacement.token := fun equal => fresh (equal ▸ owned.1)
  obtain ⟨drained, moved, transferred, released, _, _, _, stillOwned, contents, extent⟩ :=
    transfer_then_release afterValid retained replacementValid distinct empty (requested.symm ▸ fits)
  exact ⟨drained, moved, transferred, released, stillOwned, contents, extent.trans requested⟩

end Truss.PortableStorage
