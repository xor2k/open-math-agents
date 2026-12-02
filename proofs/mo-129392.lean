import OMAStatements.S_mo_129392
import Mathlib

open MeasureTheory OMA.S_mo_129392

theorem OMA.solution : type_of% @OMA.S_mo_129392.main := by
  intro α _ ⟨W, hW⟩
  have hμ : (volume : Measure (AddCircle (1 : ℝ))) Set.univ ≠ ⊤ := by
    rw [AddCircle.measure_univ]; exact ENNReal.ofReal_ne_top
  let e : L2T := indicatorConstLp 2 MeasurableSet.univ hμ (1 : ℂ)
  have hVe : V α e = e := rfl
  have hne : e ≠ 0 := by
    intro h0
    have := norm_indicatorConstLp (μ := (volume : Measure (AddCircle (1 : ℝ)))) (s := Set.univ)
      (p := 2) (hs := MeasurableSet.univ) (hμs := hμ) (c := (1 : ℂ)) (by norm_num) (by norm_num)
    change ‖e‖ = _ at this
    rw [h0] at this
    simp [measureReal_def, AddCircle.measure_univ] at this
  set x : L2Z := W.symm e with hx
  have hUx : U x = x := by
    apply W.injective
    have hWx : W x = e := W.apply_symm_apply e
    rw [hW, hWx, hVe]
  have hconst : ∀ n : ℤ, x n = x (n - 1) := by
    intro n
    have := congrArg (fun y : L2Z => y n) hUx
    exact this.symm
  have hall : ∀ n : ℤ, ‖x n‖ = ‖x 0‖ := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hconst, add_sub_cancel_right, ih]
    | pred i ih => rw [← hconst, ih]
  have hsum : Summable (fun n : ℤ => ‖x n‖ ^ (2 : ℝ)) := by
    have h := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num)] at h
    simpa using h
  have hz : x = 0 := by
    have h0 : ‖x 0‖ ^ (2 : ℝ) = 0 := by
      have : Summable (fun _ : ℤ => ‖x 0‖ ^ (2 : ℝ)) := by
        simpa [hall] using hsum
      exact (summable_const_iff _).1 this
    have h00 : x 0 = 0 := by
      have := (Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).1 h0
      exact norm_eq_zero.1 this
    ext n
    have := hall n
    rw [h00, norm_zero] at this
    simpa using this
  apply hne
  have hWx : W x = e := W.apply_symm_apply e
  rw [← hWx, hz, map_zero]
