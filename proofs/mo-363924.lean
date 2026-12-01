import OMAStatements.S_mo_363924

open OMA.S_mo_363924
open Set

private theorem hasDerivAt_posPart_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ (n + 2))
      ((↑(n + 2) : ℝ) * (max 0 x) ^ (n + 1)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 2))
      ((↑(n + 2) : ℝ) * x ^ (n + 1)) x := by
    simpa using hasDerivAt_pow (n + 2) x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hzero : (max 0 x) ^ (n + 1) = 0 := by simp [max_eq_left hx.le]
    rw [hzero, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono ?_)
    intro t ht
    simp [max_eq_left ht.le]
  · have hleft : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ (n + 2)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_left (mem_Iic.mp ht), pow_succ]) (by simp [pow_succ])
    have hpow_zero : HasDerivAt (fun t : ℝ => t ^ (n + 2)) 0 0 := by
      simpa [pow_succ] using hpow
    have hright : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ (n + 2)) 0 (Ici 0) 0 :=
      hpow_zero.hasDerivWithinAt.congr
        (fun t ht => by rw [max_eq_right (mem_Ici.mp ht)]) (by simp)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    simpa [pow_succ] using hleft.union hright
  · rw [max_eq_right hx.le]
    refine hpow.congr_of_eventuallyEq ((lt_mem_nhds hx).mono ?_)
    intro t ht
    simp only [max_eq_right ht.le]

private theorem hasDerivAt_shifted_posPart_pow (n : ℕ) (C x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 (t + C)) ^ (n + 2))
      ((↑(n + 2) : ℝ) * (max 0 (x + C)) ^ (n + 1)) x := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (hasDerivAt_posPart_pow n (x + C)).comp x ((hasDerivAt_id x).add_const C)

theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  constructor
  · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro M p x N _
    have h : F (M + N) p x - F M p x = N := by
      unfold F
      ring
    rw [h, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · intro K hK
    let ε : ℝ := (9 / 256) / (K + 1)
    have hK' : 0 < K + 1 := by positivity
    have hε : 0 < ε := div_pos (by norm_num) hK'
    have hfirst (x : ℝ) :
        HasDerivAt (u ε (1 / 4)) ((max 0 (x + 1 / 4)) ^ 2 / 4) x := by
      unfold u
      convert! ((hasDerivAt_shifted_posPart_pow 1 (1 / 4) x).div_const 12).const_add ε
        using 1
      norm_num
      ring
    have hfirst_eq : deriv (u ε (1 / 4)) = fun x => (max 0 (x + 1 / 4)) ^ 2 / 4 :=
      funext fun x => (hfirst x).deriv
    have hsecond (x : ℝ) :
        HasDerivAt (deriv (u ε (1 / 4))) (max 0 (x + 1 / 4) / 2) x := by
      rw [hfirst_eq]
      convert! (hasDerivAt_shifted_posPart_pow 0 (1 / 4) x).div_const 4 using 1
      norm_num
      ring
    have hsecond_eq : deriv (deriv (u ε (1 / 4))) = fun x => max 0 (x + 1 / 4) / 2 :=
      funext fun x => (hsecond x).deriv
    refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ (1 + 1) (u ε (1 / 4))
      rw [contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
      refine ⟨fun x => (hfirst x).differentiableAt, by simp,
        fun x => (hsecond x).differentiableAt, ?_⟩
      rw [hsecond_eq]
      exact (continuous_const.max (continuous_id.add continuous_const)).div_const 2
    · intro x _
      unfold u
      positivity
    · intro x
      rw [F, (hsecond x).deriv, (hfirst x).deriv, abs_of_nonneg (by positivity)]
      rw [show (max 0 (x + 1 / 4)) ^ 2 / 4 = (max 0 (x + 1 / 4) / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity), sub_self]
    · have hmul : ε * (K + 1) = 9 / 256 := div_mul_cancel₀ _ (ne_of_gt hK')
      have hleft : u ε (1 / 4) (-1 / 2) = ε := by norm_num [u, max_def]
      have hright : u ε (1 / 4) (1 / 2) = ε + 9 / 256 := by norm_num [u, max_def]
      rw [hleft, hright]
      exact (lt_div_iff₀ hε).2 (by nlinarith only [hmul, hε])
