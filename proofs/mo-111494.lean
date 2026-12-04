import OMAStatements.S_mo_111494

open OMA.S_mo_111494

theorem OMA.solution : type_of% @OMA.S_mo_111494.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold X
    exact (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).prodMk
      contDiff_const
  · intro p m n
    unfold X
    rw [show 2 * Real.pi * (p.2 + (n : ℝ)) =
      2 * Real.pi * p.2 + (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · intro p h
    have h₁ := congrArg Prod.fst h
    change 2 + Real.cos (2 * Real.pi * p.2) = 0 at h₁
    linarith [Real.neg_one_le_cos (2 * Real.pi * p.2)]
  · intro p
    simp [X]
  · unfold H
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).div_const _
  · intro p m n
    unfold H
    rw [show 2 * Real.pi * (p.2 + (n : ℝ)) =
      2 * Real.pi * p.2 + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  · intro p
    constructor
    · simp [X, H]
    · have hinner : HasDerivAt (fun y : ℝ => (2 * Real.pi) * y)
          (2 * Real.pi) p.2 := by
        simpa using (hasDerivAt_id p.2).const_mul (2 * Real.pi)
      have hd := ((Real.hasDerivAt_sin ((2 * Real.pi) * p.2)).comp p.2 hinner).div_const
        (2 * Real.pi)
      have hne : 2 * Real.pi ≠ 0 := by positivity
      have hh : HasDerivAt (fun y : ℝ => H (p.1, y))
          (Real.cos (2 * Real.pi * p.2)) p.2 := by
        simpa [H, Function.comp_def, mul_div_cancel_right₀, hne] using hd
      rw [hh.deriv]
      unfold X
      ring
  · intro p
    simp [F]
  · intro p t
    have h := (hasDerivAt_id t).mul_const (2 + Real.cos (2 * Real.pi * p.2))
    simpa [F, X] using ((h.const_add p.1).prodMk (hasDerivAt_const t p.2))
  · rintro ⟨φ, v, h⟩
    have hquarter : project (F (1 / 2) (0, 1 / 4)) = project (0, 1 / 4) := by
      have hc : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
        rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have hF : F (1 / 2) (0, 1 / 4) = (1, 1 / 4) := by
        simp only [F]
        rw [hc]
        norm_num
      rw [hF]
      apply Prod.ext
      · change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        simp
      · rfl
    have hv : project ((1 / 2) * v.1, (1 / 2) * v.2) = 0 := by
      have hh := h (1 / 2) (0, 1 / 4)
      rw [hquarter] at hh
      exact add_left_cancel (by simpa only [add_zero] using hh.symm :
        φ (project (0, 1 / 4)) + project ((1 / 2) * v.1, (1 / 2) * v.2) =
        φ (project (0, 1 / 4)) + 0)
    have hhalf := h (1 / 2) (0, 1 / 2)
    rw [hv, add_zero] at hhalf
    have he := congrArg Prod.fst (φ.injective hhalf)
    have hc : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    have hF : F (1 / 2) (0, 1 / 2) = (1 / 2, 1 / 2) := by
      simp only [F]
      rw [hc]
      norm_num
    rw [hF] at he
    change (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = (0 : AddCircle (1 : ℝ)) at he
    have hz : ∃ n : ℤ, (n : ℝ) = 1 / 2 := by
      rw [AddCircle.coe_eq_zero_iff] at he
      obtain ⟨n, hn⟩ := he
      exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩
    obtain ⟨n, hn⟩ := hz
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
