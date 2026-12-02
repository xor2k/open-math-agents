import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1
import Mathlib

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hg
  have hn : 1 ≤ g.n := by
    apply Nat.pos_of_ne_zero
    intro hzero
    -- At index zero the matrices are one by one, so their commutators vanish.
    have : Subsingleton (Fin (g.n + 1)) := by
      rw [hzero]
      change Subsingleton (Fin 1)
      infer_instance
    obtain ⟨X, _, Y, _, hXY⟩ := hg.1
    apply hXY
    apply sub_eq_zero.mpr
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Subsingleton.elim j i, Subsingleton.elim a i, mul_comm]
  obtain ⟨C, hC, order, horder, T, hT, hcurvature, hstress, k, m, hgap, hcutoff⟩ := h g hn hg
  exact ⟨C, hC, order, horder, T, hT, hcurvature, hstress,
    1 / ((k : ℝ) + 1), (m : ℝ) + 1, by positivity, by positivity, hgap, hcutoff⟩
