import OMAStatements.S_mo_515092

namespace PolygonDisproof

open OMA.S_mo_515092

private def vertices (i : ℕ) : ℝ × ℝ :=
  match i % 5 with
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (2, 2)
  | 3 => (0, 2)
  | _ => (1, 1)

private lemma segmentCoordinates {p u v : ℝ × ℝ} (h : p ∈ segment ℝ u v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a * u.1 + b * v.1 = p.1 ∧ a * u.2 + b * v.2 = p.2 := by
  rcases h with ⟨a, b, ha, hb, hab, hp⟩
  exact ⟨a, b, ha, hb, hab, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma simple : SimplePolygon 5 vertices := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [vertices]
  · intro i j hij hj hwrap
    have hi : i < 5 := by omega
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := segmentCoordinates hp
    obtain ⟨c, d, hc, hd, hcd, hx', hy'⟩ := segmentCoordinates hq
    interval_cases i <;> interval_cases j
    all_goals first | omega | (norm_num [vertices] at hx hy hx' hy' <;> linarith)
  · intro i hi p hp
    obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := segmentCoordinates hp.1
    obtain ⟨c, d, hc, hd, hcd, hx', hy'⟩ := segmentCoordinates hp.2
    apply Set.mem_singleton_iff.mpr
    apply Prod.ext
    all_goals
      interval_cases i <;> norm_num [vertices] at hx hy hx' hy' ⊢ <;> linarith
  · intro i hi
    interval_cases i <;> norm_num [vertices, cross]
  · norm_num [Finset.sum_range_succ, vertices]

end PolygonDisproof

open OMA.S_mo_515092 PolygonDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515092.main) := by
  intro h
  have hn : ∀ i < 5, Ear 5 vertices i →
      ¬ Obtuse (vertices i) (vertices (i + 1)) (vertices (i + 2)) := by
    intro i hi _
    interval_cases i <;> norm_num [vertices, Obtuse, dot]
  have perpendicular := h 5 vertices (by decide) simple hn 2 (by decide)
  norm_num [vertices, dot] at perpendicular
