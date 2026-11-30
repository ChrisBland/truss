import Std.Tactic

namespace Truss.PrefixCoverage

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def Comparison.holds : Comparison → Int → Int → Prop
  | .eq, lhs, rhs => lhs = rhs
  | .ne, lhs, rhs => lhs ≠ rhs
  | .lt, lhs, rhs => lhs < rhs
  | .le, lhs, rhs => lhs ≤ rhs
  | .gt, lhs, rhs => lhs > rhs
  | .ge, lhs, rhs => lhs ≥ rhs

abbrev Memory := Nat → Nat → Int → Int

structure Claim where
  content : Nat
  lane : Nat
  start : Int
  stop : Int
  comparison : Comparison
  threshold : Int

def Claim.admits (claim : Claim) (index : Int) : Prop :=
  claim.start ≤ index ∧ index < claim.stop

def Claim.holds (claim : Claim) (memory : Memory) : Prop :=
  ∀ index, claim.admits index →
    claim.comparison.holds (memory claim.content claim.lane index) claim.threshold

def Claim.compatible (support goal : Claim) : Prop :=
  support.content = goal.content ∧ support.lane = goal.lane ∧
    support.comparison = goal.comparison ∧ support.threshold = goal.threshold

structure GuardedClaim where
  claim : Claim
  guard : Prop

theorem establishes_from_arbitrary_index {memory : Memory} {goal : Claim}
    {facts : List GuardedClaim}
    (checked : ∀ support ∈ facts, support.guard → support.claim.holds memory)
    (covered : ∀ index, goal.admits index → ∃ support ∈ facts,
      support.guard ∧ support.claim.compatible goal ∧ support.claim.admits index) :
    goal.holds memory := by
  intro index inside
  obtain ⟨support, member, active, ⟨content, lane, comparison, threshold⟩, inSupport⟩ :=
    covered index inside
  have atIndex := checked support member active index inSupport
  simpa only [content, lane, comparison, threshold] using atIndex

theorem singleton_from_observation {memory : Memory} {claim : Claim}
    (width : claim.stop = claim.start + 1)
    (observed : claim.comparison.holds (memory claim.content claim.lane claim.start) claim.threshold) :
    claim.holds memory := by
  intro index inside
  obtain ⟨lower, upper⟩ := inside
  have exactIndex : index = claim.start := by omega
  simpa only [exactIndex] using observed

theorem relative_index {start count position : Int} :
    start ≤ start + position ∧ start + position < start + count ↔
      0 ≤ position ∧ position < count := by omega

theorem empty_prefix {claim : Claim} {memory : Memory} (empty : claim.stop ≤ claim.start) :
    claim.holds memory := by
  intro _ inside
  obtain ⟨lower, upper⟩ := inside
  omega

theorem extends_by_point {claim : Claim} {memory : Memory}
    (prior : claim.holds memory)
    (point : claim.comparison.holds (memory claim.content claim.lane claim.stop) claim.threshold) :
    ({ claim with stop := claim.stop + 1 }).holds memory := by
  intro index inside
  have lower : claim.start ≤ index := inside.1
  have upper : index < claim.stop + 1 := inside.2
  by_cases earlier : index < claim.stop
  · exact prior index ⟨lower, earlier⟩
  · have exactIndex : index = claim.stop := by omega
    simpa only [exactIndex] using point

theorem instantiate {claim : Claim} {memory : Memory} {witness : Int}
    (universal : claim.holds memory) (within : claim.admits (claim.start + witness)) :
    claim.comparison.holds (memory claim.content claim.lane (claim.start + witness)) claim.threshold :=
  universal _ within

-- Scoped formulas read relative to the observed view. Prefix evidence covers
-- absolute positions in one content version and one projection lane.
theorem scoped_view {claim : Claim} {memory : Memory} {base extent count : Int}
    (checked : claim.holds memory) (inside : 0 ≤ count ∧ count ≤ extent)
    (left : claim.start ≤ base) (right : base + count ≤ claim.stop) :
    ∀ i, 0 ≤ i → i < count →
      i < extent ∧ claim.comparison.holds (memory claim.content claim.lane (base + i)) claim.threshold := by
  intro i lower upper
  exact ⟨by omega, checked _ ⟨by omega, by omega⟩⟩

theorem paired_sum_reverses_adjacent_order {keys rows : Int → Int}
    {keyOrigin rowOrigin first count total : Int}
    (covered : ∀ index, first ≤ index → index ≤ first + count →
      keys (keyOrigin + index) + rows (rowOrigin + index) = total) :
    (∀ index, first ≤ index → index < first + count →
      keys (keyOrigin + index) ≤ keys (keyOrigin + (index + 1))) ↔
    (∀ index, first ≤ index → index < first + count →
      rows (rowOrigin + index) ≥ rows (rowOrigin + (index + 1))) := by
  constructor <;> intro order index lower upper
  <;> have firstSum := covered index lower (by omega)
  <;> have secondSum := covered (index + 1) (by omega) (by omega)
  <;> have adjacent := order index lower upper
  <;> omega

end Truss.PrefixCoverage
