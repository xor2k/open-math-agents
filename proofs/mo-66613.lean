import OMAStatements.S_mo_66613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  set F : ℝ → ℝ := fun x => ε / 2 * (1 + Real.sin (2 / ε * (x - 1 / 2))) with hFdef
  have hF : ContDiff ℝ ⊤ F := by rw [hFdef]; fun_prop
  refine ⟨fun x => (4 * x * (1 - x)) ^ m * F x, ?_, ?_, ⟨F, hF, fun x => rfl⟩, ?_⟩
  · exact ContDiff.mul (by fun_prop) hF
  · intro x hx
    rw [Set.mem_Icc] at hx
    have g0 : 0 ≤ 4 * x * (1 - x) := by nlinarith [hx.1, hx.2]
    have g1 : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have s1 := Real.sin_le_one (2 / ε * (x - 1 / 2))
    have s2 := Real.neg_one_le_sin (2 / ε * (x - 1 / 2))
    have F0 : 0 ≤ F x := by
      simp only [hFdef]; exact mul_nonneg (by positivity) (by linarith)
    have F1 : F x ≤ ε := by
      simp only [hFdef]; nlinarith
    have p0 : 0 ≤ (4 * x * (1 - x)) ^ m := pow_nonneg g0 m
    have p1 : (4 * x * (1 - x)) ^ m ≤ 1 := pow_le_one₀ g0 g1
    constructor
    · exact mul_nonneg p0 F0
    · calc (4 * x * (1 - x)) ^ m * F x ≤ 1 * F x := by gcongr
        _ ≤ ε := by linarith
  · have hg : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) 0 (1 / 2) := by
      have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).mul ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
      exact this.congr_deriv (by norm_num [id])
    have hF' : HasDerivAt F 1 (1 / 2) := by
      have h1 : HasDerivAt (fun x : ℝ => 2 / ε * (x - 1 / 2)) (2 / ε) (1 / 2) := by
        have := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul (2 / ε)
        exact this.congr_deriv (by simp)
      have h2 := (h1.sin).const_add 1 |>.const_mul (ε / 2)
      exact h2.congr_deriv (by simp; field_simp)
    have h3 : HasDerivAt (fun x : ℝ => (4 * x * (1 - x)) ^ m * F x) _ (1 / 2) := (hg.pow m).mul hF'
    rw [h3.deriv]
    have hF12 : F (1 / 2) = ε / 2 := by simp [hFdef]
    rw [hF12]
    norm_num
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
