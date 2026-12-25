import OMAStatements.S_mo_457947
import Mathlib

open OMA.S_mo_457947

theorem OMA.solution : type_of% @OMA.S_mo_457947.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Standard sign (eps > 0): sharp a priori bound and s > 0 vanishing
    intro g s c ε u hg hc hε hu hineq
    have hce_pos : 0 < c / ε := div_pos hc hε
    have hquad : (s / 4) * u + (c / ε) * u ^ 2 ≤ 0 := by linarith
    refine ⟨?_, fun hs => ?_⟩
    · by_cases hu0 : u = 0
      · rw [hu0]; exact le_max_left 0 _
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have hlin : s / 4 + (c / ε) * u ≤ 0 := by nlinarith
        have hub : u ≤ -ε * s / (4 * c) := by
          have : (c / ε) * u ≤ -s / 4 := by linarith
          rw [show -ε * s / (4 * c) = (-s / 4) / (c / ε) by field_simp [hc.ne', hε.ne']]
          exact (le_div_iff₀' hce_pos).mpr this
        exact hub.trans (le_max_right 0 _)
    · have hu0 : u = 0 := by
        by_contra hne
        have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hne)
        nlinarith
      subst hu0
      simp at hineq
      exact ⟨rfl, le_antisymm hineq hg⟩
  · -- (2) Flipped sign (eps < 0): arbitrarily large Weitzenbock solutions
    intro s c ε M hc hε
    have hce_neg : c / ε < 0 := div_neg_of_pos_of_neg hc hε
    have hm_pos : 0 < -(c / ε) := by linarith
    let u : ℝ := max (max M 1) (max 0 (s / (4 * (-(c / ε)))) + 1)
    have hM_le : M ≤ u := le_trans (le_max_left M 1) (le_max_left _ _)
    have hu_nn : 0 ≤ u := le_trans (by norm_num) (le_trans (le_max_right M 1) (le_max_left _ _))
    have hu_big : s / (4 * (-(c / ε))) ≤ u :=
      le_trans (by linarith [le_max_right 0 (s / (4 * (-(c / ε))))]) (le_max_right _ _)
    let g : ℝ := -(s / 4) * u - (c / ε) * u ^ 2
    have hg_nn : 0 ≤ g := by
      dsimp only [g]
      have hmul : s / 4 ≤ -(c / ε) * u := by
        have := mul_le_mul_of_nonneg_left hu_big hm_pos.le
        have hsimp : -(c / ε) * (s / (4 * -(c / ε))) = s / 4 := by
          field_simp [hm_pos.ne', hε.ne]
        linarith
      nlinarith
    exact ⟨g, u, hg_nn, hM_le, hu_nn, by dsimp only [g]; ring⟩
  · -- (3) Sharpness of u* = -eps * s / (4 c) when s < 0
    intro s c ε hs hc hε
    dsimp only
    have hpos : 0 < -ε * s / (4 * c) := div_pos (by nlinarith) (by positivity)
    refine ⟨hpos, ?_⟩
    field_simp [hc.ne', hε.ne']; ring
