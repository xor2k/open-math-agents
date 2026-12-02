import OMAStatements.S_mo_314180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨j, hj⟩ := exists_nat_gt M
  have hjpos : (0:ℝ) < j := lt_of_le_of_lt (by
    have := hM 0 (by simp)
    exact (norm_nonneg _).trans this) hj
  have hjn : 0 < j := by exact_mod_cast hjpos
  have hj0 : (j:ℤ) ≠ 0 := by omega
  have hc : IsCoprime (j:ℤ) 1 := isCoprime_one_right
  have e := h j 1 hj0 hc
  have hmem : ((1:ℤ):ℝ) / ((j:ℤ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    push_cast
    constructor
    · positivity
    · rw [div_le_one hjpos]; 
      exact_mod_cast hjn
  have := hM _ hmem
  rw [e, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have h2 : (j:ℝ) ≤ Real.sqrt (((j:ℤ):ℝ)^2 + ((1:ℤ):ℝ)^2) := by
    apply Real.le_sqrt_of_sq_le
    push_cast; nlinarith
  linarith
