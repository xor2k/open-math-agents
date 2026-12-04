import OMAStatements.S_mo_312885
open OMA.S_mo_312885

lemma mo312885_sinh_deriv (R x : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ => R * Real.sinh (r / R)) (Real.cosh (x / R)) x := by
  convert (((hasDerivAt_id x).div_const R).sinh.const_mul R) using 1 <;>
    first | rfl | (simp only [id] <;> field_simp [hR] <;> ring)

lemma mo312885_cosh_deriv (R x : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ => R ^ 2 * Real.cosh (r / R)) (R * Real.sinh (x / R)) x := by
  convert (((hasDerivAt_id x).div_const R).cosh.const_mul (R ^ 2)) using 1 <;>
    first | rfl | (simp only [id] <;> field_simp [hR] <;> ring)

lemma mo312885_integral (R a : ℝ) (hR : R ≠ 0) :
    (∫ r in (0 : ℝ)..a, R * Real.sinh (r / R)) =
      R ^ 2 * Real.cosh (a / R) - R ^ 2 := by
  have hc : Continuous (fun r : ℝ => R * Real.sinh (r / R)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => mo312885_cosh_deriv R x hR) (hc.intervalIntegrable 0 a)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_312885.main := by
  constructor
  · intro R a hR ha
    dsimp only
    have hRne : R ≠ 0 := ne_of_gt hR
    have hf : R * Real.sinh (a / R) ≠ 0 :=
      ne_of_gt (mul_pos hR (Real.sinh_pos_iff.mpr (div_pos ha hR)))
    have harea :
        (-1 / R ^ 2) * (2 * Real.pi *
          (∫ r in (0 : ℝ)..a, R * Real.sinh (r / R))) =
          2 * Real.pi * (1 - Real.cosh (a / R)) := by
      rw [mo312885_integral R a hRne]
      field_simp [hRne] <;> ring
    have hrim :
        (deriv (fun r : ℝ => R * Real.sinh (r / R)) a /
          (R * Real.sinh (a / R))) * (2 * Real.pi * (R * Real.sinh (a / R))) =
          2 * Real.pi * Real.cosh (a / R) := by
      rw [(mo312885_sinh_deriv R a hRne).deriv]
      field_simp [hf]
    refine ⟨harea, hrim, ?_⟩
    rw [harea, hrim]
    ring
  · intro R hR
    refine ⟨R * Real.log 2, mul_pos hR (Real.log_pos (by norm_num)), ?_⟩
    have harg : (R * Real.log 2) / R = Real.log 2 := by
      field_simp [ne_of_gt hR]
    have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [harg, hcosh]
    constructor <;> ring
