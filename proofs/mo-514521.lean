import OMAStatements.S_mo_514521

/-!
The proposed loss set consists of terminal losses and certain positions with one live hand
and no special move available. Mark a position as winning if it is a terminal win or has a
move into the proposed loss set. The finite check shows that a nonterminal position whose
every move leads to a marked win belongs to the loss set. Thus every derivation of
`Forced` stays within these marks, and the initial position has neither mark.
-/

namespace OMA.Mo514521

open OMA.S_mo_514521

private instance (p : Pos) : Decidable p.over := by
  unfold Pos.over
  infer_instance

private def pairs : List Hands :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).map fun b => (a, b)

private theorem mem_pairs (h : Hands) : h ∈ pairs := by
  rcases h with ⟨a, b⟩
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr
    ⟨b, List.mem_finRange b, rfl⟩⟩

private def attacks (p : Pos) : List Pos :=
  (List.finRange 2).flatMap fun i =>
    (List.finRange 2).filterMap fun j =>
      if hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 then
        some ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩
      else none

private def specials (p : Pos) : List Pos :=
  if p.moverUsedSpecial = true then [] else
    pairs.filterMap fun h =>
      if h.1 + h.2 = p.mover.1 + p.mover.2 ∧ h ≠ p.mover ∧ h ≠ p.mover.swap then
        some ⟨p.other, h, p.otherUsedSpecial, true⟩
      else none

private def options (p : Pos) : List Pos :=
  if p.over then [] else attacks p ++ specials p

private theorem pair_changed (c d : ZMod 5) (h : Hands) :
    ({c, d} : Set (ZMod 5)) ≠ {h.1, h.2} ↔ (c, d) ≠ h ∧ (c, d) ≠ h.swap := by
  rcases h with ⟨a, b⟩
  simp only [ne_eq, Set.pair_eq_pair_iff, Prod.swap, Prod.mk.injEq, not_or]

private theorem mem_attacks {p q : Pos} :
    q ∈ attacks p ↔ ∃ i j : Fin 2, hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 ∧
      (⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩ : Pos) = q := by
  simp only [attacks, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
    ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false, and_assoc]

private theorem mem_specials {p q : Pos} :
    q ∈ specials p ↔ p.moverUsedSpecial = false ∧ ∃ c d : ZMod 5,
      c + d = p.mover.1 + p.mover.2 ∧ ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} ∧
        (⟨p.other, (c, d), p.otherUsedSpecial, true⟩ : Pos) = q := by
  cases h : p.moverUsedSpecial <;> simp only [specials, h, Bool.false_eq_true,
    Bool.true_eq_false, if_false, if_true, List.not_mem_nil, false_and, true_and]
  simp only [List.mem_filterMap, mem_pairs, true_and, Prod.exists, ite_eq_iff,
    Option.some.injEq, reduceCtorEq, and_false, or_false, pair_changed, and_assoc]

private theorem mem_options {p q : Pos} : q ∈ options p ↔ Move p q := by
  constructor
  · intro hm
    by_cases h : p.over
    · simp [options, h] at hm
    · simp only [options, h, if_false, List.mem_append, mem_attacks, mem_specials] at hm
      rcases hm with ⟨i, j, hi, hj, rfl⟩ | ⟨hu, c, d, hs, hd, rfl⟩
      · exact .attack p i j h hi hj
      · exact .special p c d h hu hs hd
  · intro hm
    cases hm with
    | attack i j h hi hj =>
      simp only [options, h, if_false, List.mem_append, mem_attacks]
      exact Or.inl ⟨i, j, hi, hj, rfl⟩
    | special c d h hu hs hd =>
      simp only [options, h, if_false, List.mem_append, mem_specials]
      exact Or.inr ⟨hu, c, d, hs, hd, rfl⟩

/-- These opponent pairs acquire or retain a hand of value `-x` when hit by
a player whose sole live hand has value `x`. -/
private def doomedAfterHit (x : ZMod 5) (h : Hands) : Bool :=
  x != 0 && decide (h = (0, -(x + x)) ∨ h = (-(x + x), 0) ∨
    h = (-(x + x), -(x + x)) ∨ h = (-x, -x))

private def markedLoss (p : Pos) : Bool :=
  decide (p.mover = (0, 0)) ||
    (p.moverUsedSpecial &&
      ((p.mover.1 == 0 && doomedAfterHit p.mover.2 p.other) ||
       (p.mover.2 == 0 && doomedAfterHit p.mover.1 p.other)))

private def markedWin (p : Pos) : Bool :=
  decide (p.other = (0, 0) ∧ p.mover ≠ (0, 0)) || (options p).any markedLoss

private def positions : List Pos :=
  pairs.flatMap fun a => pairs.flatMap fun b =>
    [⟨a, b, false, false⟩, ⟨a, b, false, true⟩, ⟨a, b, true, false⟩, ⟨a, b, true, true⟩]

private theorem mem_positions (p : Pos) : p ∈ positions := by
  rcases p with ⟨a, b, u, v⟩
  refine List.mem_flatMap.mpr ⟨a, mem_pairs a, List.mem_flatMap.mpr ⟨b, mem_pairs b, ?_⟩⟩
  cases u <;> cases v <;> simp

private def closedAt (p : Pos) : Bool :=
  decide p.over || !(List.all (options p) markedWin) || markedLoss p

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_closed : positions.all closedAt = true := by
  decide +kernel

private theorem marked_of_forced {b : Bool} {p : Pos} (h : Forced b p) :
    (if b then markedWin p else markedLoss p) = true := by
  induction h with
  | otherLost p ho hm => simp [markedWin, ho, hm]
  | moverLost p hm => simp [markedLoss, hm]
  | move p q hp _ ih =>
    have hq : (options p).any markedLoss = true :=
      List.any_eq_true.mpr ⟨q, mem_options.mpr hp, ih⟩
    simp [markedWin, hq]
  | allMoves p hp _ ih =>
    have hm : (options p).all markedWin = true :=
      List.all_eq_true.mpr fun q hq => ih q (mem_options.mp hq)
    have hc := List.all_eq_true.mp check_closed p (mem_positions p)
    simpa [closedAt, hp, hm] using hc

private theorem start_unmarked : markedWin start = false ∧ markedLoss start = false := by
  decide +kernel

end OMA.Mo514521

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  intro h
  rcases h with h | h
  · exact Bool.false_ne_true (Mo514521.start_unmarked.1.symm.trans (Mo514521.marked_of_forced h))
  · exact Bool.false_ne_true (Mo514521.start_unmarked.2.symm.trans (Mo514521.marked_of_forced h))
