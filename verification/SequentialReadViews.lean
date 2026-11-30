import SequentialConditions

namespace Truss.TypedCore.ReadViews

private def lit (value : Nat) (fits : value < wordLimit := by decide) : Expr :=
  .literal ⟨value, fits⟩

private def zero : Word := ⟨0, by decide⟩
private def one : Word := ⟨1, by decide⟩

theorem window_fields (caller : State) (view : ReadView) (start stop : Expr) (first last : Word)
    (startEval : start.eval caller = .ok first) (stopEval : stop.eval caller = .ok last)
    (ordered : first.val ≤ last.val) (within : last.val ≤ view.extent.val) :
    ∃ window, evalReadWindow caller view start stop = .ok window ∧
      window.extent.val = last.val - first.val ∧
      ∀ index lane, window.field index lane = view.field (first.val + index) lane := by
  let extent : Word := ⟨last.val - first.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) last.isLt⟩
  refine ⟨⟨extent, fun index => view.field (first.val + index)⟩, ?_, rfl, fun _ _ => rfl⟩
  simp [evalReadWindow, startEval, stopEval, ordered, within, extent, bind, Except.bind, pure, Except.pure]

def compareFirst : Command := .branch
  (.equal (.viewField 0 0 8 (lit 0)) (.viewField 1 0 8 (lit 0)))
  (.ret (lit 1)) (.ret (lit 0))

def observe : Command :=
  .seq (.seq (.assign 40 (.viewField 0 0 64 (.local 24)))
             (.assign 41 (.viewField 0 1 64 (.local 24))))
    (.seq (.branch
      (.or (.not (.less (.local 40) (.viewLength 1))) (.equal (.viewLength 2) (lit 0)))
      (.retTagged one [(1, .local 24)]) .skip)
    (.seq (.readCall 48 false [.window 0 1 (.local 40) (.add (.local 40) (lit 1)), .whole 1 2] compareFirst)
      (.branch (.equal (.local 48) (lit 1))
        (.retTagged zero [(1, .local 41)]) (.retTagged one [(1, .local 24)]))))

def inspect : Command :=
  .seq (.readCall 56 true [.whole 0 0, .whole 1 1, .whole 2 2, .scalar 24 (.local 24)] observe)
    (.branch (.equal (.local 56) (lit 0)) (.seq (.assign 40 (.local 57)) (.ret (.local 40)))
      (.branch (.equal (.local 56) (lit 1)) (.seq (.assign 48 (.local 57)) (.ret (.local 48)))
        .rejectTag))

def publishVacancy : Command :=
  .seq (.store (.local 24) (.local 32)) (.ret (lit 0))

theorem publish_vacancy (entry : State) (position marker : Word)
    (atSlot : entry.locals 24 = some position) (markerSlot : entry.locals 32 = some marker)
    (inBounds : position.val < entry.extent.val) :
    execute 2 publishVacancy entry = .returned zero (entry.write position.val marker) ∧
      (entry.write position.val marker).cells position.val = marker ∧
      Frame (· = position.val) entry (entry.write position.val marker) := by
  have stored : entry.store (.local 24) (.local 32) = .ok (entry.write position.val marker) := by
    simp [State.store, State.checkedIndex, Expr.eval, atSlot, markerSlot, inBounds,
      bind, Except.bind, pure, Except.pure]
  refine ⟨?_, entry.read_same _ _, rfl, ?_, [⟨position.val, marker⟩], rfl, ?_⟩
  · simp [publishVacancy, execute, evalOutcome, stored, lit, Expr.eval, zero]
  · intro index distinct
    exact entry.read_disjoint position.val index marker distinct
  · intro write member
    rw [List.mem_singleton] at member
    exact congrArg Write.index member

private def rowView : ReadView where
  extent := one
  field row offset :=
    if row = 0 then
      if offset = 0 then some one else if offset = 1 then some ⟨37, by decide⟩ else none
    else none

private def byteView : ReadView where
  extent := ⟨3, by decide⟩
  field index offset := if offset = 0 then
    if index = 0 then some ⟨9, by decide⟩ else
    if index = 1 then some ⟨21, by decide⟩ else
    if index = 2 then some ⟨15, by decide⟩ else none
  else none

private def keyView (value extent : Word) : ReadView where
  extent := extent
  field index offset := if index = 0 ∧ offset = 0 ∧ extent ≠ zero then some value else none

private def entry (key : ReadView) : State where
  locals := fun slot => if slot = 24 then some zero else none
  extent := zero
  cells := fun _ => zero
  writes := []
  views := fun slot =>
    if slot = 0 then some rowView else if slot = 1 then some byteView else if slot = 2 then some key else none

/-- Equal and unequal keys exercise the shifted comparison and both tagged
    continuations. The empty key skips call argument evaluation altogether. -/
theorem fixture_results :
    (∃ hit, execute 20 inspect (entry (keyView ⟨21, by decide⟩ one)) =
      .returned ⟨37, by decide⟩ hit ∧ hit.writes = []) ∧
    (∃ miss, execute 20 inspect (entry (keyView ⟨9, by decide⟩ one)) =
      .returned zero miss ∧ miss.writes = []) ∧
    (∃ empty, execute 20 inspect (entry (keyView zero zero)) =
      .returned zero empty ∧ empty.writes = []) := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- The view argument checks both bounds even if the callee ignores its input. -/
example : ∃ state,
    execute 2 (.readCall 0 false [.window 0 1 (lit 2) (lit 4)] (.ret (lit 1)))
      (entry (keyView zero one)) = .trapped .invalidSubview state := ⟨_, rfl⟩

example : ∃ final, execute 5
    (.readCall 0 false [.exclusive, .whole 1 1]
      (.seq (.store (lit 0) (.viewField 1 0 8 (lit 1))) (.ret (lit 0))))
    { entry (keyView zero one) with extent := one } = .next final ∧
      (final.cells 0).val = 21 ∧ final.writes.length = 1 := ⟨_, rfl, rfl, rfl⟩

end Truss.TypedCore.ReadViews
