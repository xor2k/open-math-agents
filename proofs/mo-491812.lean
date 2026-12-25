import OMAStatements.S_mo_491812

theorem OMA.solution : type_of% @OMA.S_mo_491812.main := by
  have hnome : ∀ τ : ℂ,
      ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
    intro τ
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hlognome : ∀ τ : ℂ,
      -Real.log ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = 2 * Real.pi * τ.im := by
    intro τ
    rw [hnome τ, Real.log_exp]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm v hnonneg hpos hne M
    obtain ⟨i0, hi0⟩ := hpos
    have hMpos : 0 < M := lt_of_lt_of_le hi0 (Finset.le_sup' v (Finset.mem_univ i0))
    have hM_le_sum : M ≤ ∑ i, v i := by
      have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne v
      rw [show M = v j from hj]
      exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
    have hsum_le : ∑ i, v i ≤ (m : ℝ) * M := by
      calc ∑ i : Fin m, v i
          ≤ ∑ _i : Fin m, M := Finset.sum_le_sum (fun i _ => Finset.le_sup' v (Finset.mem_univ i))
        _ = (m : ℝ) * M := by simp
    have hsum_pos : 0 < ∑ i, v i := lt_of_lt_of_le hMpos hM_le_sum
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    constructor
    · exact neg_le_neg (Real.log_le_log hMpos hM_le_sum)
    · have h1 := Real.log_le_log hsum_pos hsum_le
      rw [Real.log_mul hmpos.ne' hMpos.ne'] at h1
      linarith
  · intro τ
    exact ⟨hnome τ, hlognome τ⟩
  · intro g hg τ hne q
    constructor
    · have hsup_eq : Finset.univ.sup' hne (fun k => ‖q k‖) =
          Real.exp (-(2 * Real.pi * Finset.univ.inf' hne (fun k => (τ k).im))) := by
        apply le_antisymm
        · apply Finset.sup'_le
          intro k hk
          rw [hnome (τ k)]
          apply Real.exp_le_exp.mpr
          have hinf : Finset.univ.inf' hne (fun j => (τ j).im) ≤ (τ k).im :=
            Finset.inf'_le (fun j => (τ j).im) hk
          have hpi : 0 ≤ 2 * Real.pi := by positivity
          nlinarith
        · obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j => (τ j).im)
          rw [hk_eq, ← hnome (τ k)]
          exact Finset.le_sup' (fun j => ‖q j‖) hk
      rw [hsup_eq, Real.log_exp]
      ring
    · have hprod_eq : ∏ k, ‖q k‖ = Real.exp (-(2 * Real.pi * ∑ k, (τ k).im)) := by
        simp_rw [q, hnome]
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hprod_eq, Real.log_exp]
      ring
  · intro τ c C₁ C₂ hC1 hle1 hle2 q
    have hqpos : 0 < q := by dsimp only [q]; rw [hnome τ]; exact Real.exp_pos _
    have hcpos : 0 < c := lt_of_lt_of_le hC1 hle1
    have hC2pos : 0 < C₂ := lt_of_lt_of_le hcpos hle2
    rw [Real.log_mul hqpos.ne' hcpos.ne']
    have hqlog : -Real.log q = 2 * Real.pi * τ.im := hlognome τ
    have hdiff : -Real.log q - Real.log c - 2 * Real.pi * τ.im = -Real.log c := by
      linarith
    have heq : -(Real.log q + Real.log c) - 2 * Real.pi * τ.im = -Real.log c := by
      linarith
    rw [heq, abs_neg]
    have h1 : Real.log C₁ ≤ Real.log c := Real.log_le_log hC1 hle1
    have h2 : Real.log c ≤ Real.log C₂ := Real.log_le_log hcpos hle2
    rw [abs_le]
    constructor
    · calc -max |Real.log C₁| |Real.log C₂|
          ≤ -|Real.log C₁| := neg_le_neg (le_max_left _ _)
        _ ≤ Real.log C₁ := neg_abs_le _
        _ ≤ Real.log c := h1
    · calc Real.log c
          ≤ Real.log C₂ := h2
        _ ≤ |Real.log C₂| := le_abs_self _
        _ ≤ max |Real.log C₁| |Real.log C₂| := le_max_right _ _
