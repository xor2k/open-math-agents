import OMAStatements.S_mo_46219

open OMA.S_mo_46219

theorem OMA.solution : type_of% @OMA.S_mo_46219.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A s t b R hs hR h
    let u := (t-b)/s
    have hu : R ≤ |u| := by
      rw [show u = (t-b)/s from rfl, abs_div, abs_of_pos hs, le_div_iff₀ hs]
      exact (mul_comm R s).le.trans h
    have hsq : R^2 ≤ u^2 := by
      simpa using pow_le_pow_left₀ hR hu 2
    have he : |1-u^2| ≤ 4 * Real.exp (u^2/4) := by
      have ha := Real.add_one_le_exp (u^2/4)
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    unfold atom mexicanHat
    rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 hs), abs_mul,
      abs_of_pos (Real.exp_pos _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ 4 * Real.exp (u^2/4) * Real.exp (-(u^2)/2) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        linarith
  · intro A s t b R hs hR h
    let u := (t-b)/s
    have hu : R ≤ |u| := by
      rw [show u = (t-b)/s from rfl, abs_div, abs_of_pos hs, le_div_iff₀ hs]
      exact (mul_comm R s).le.trans h
    have hn := abs_pos.mp (hR.trans_le hu)
    unfold atom
    rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 hs)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change |shannon u| ≤ _
    rw [shannon, if_neg hn, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    refine div_le_div₀ (by norm_num) ?_ (by positivity) (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
    apply (abs_sub _ _).trans
    linarith [Real.abs_sin_le_one (2*Real.pi*u), Real.abs_sin_le_one (Real.pi*u)]
  · intro J inst raw h
    simp only [windows, div_pow, Real.sq_sqrt h.le, ← Finset.sum_div]
    exact div_self h.ne'
  · intro E F _ _ _ _ _ _ W S
    have hadj (c : F) (x : E) : inner ℂ (S c) x = inner ℂ c (W x) :=
      ContinuousLinearMap.adjoint_inner_left W.toContinuousLinearMap x c
    have hd (c : F) (x : E) :
        ‖c-W x‖^2 = ‖c-W (S c)‖^2 + ‖S c-x‖^2 := by
      simp only [norm_sub_sq (𝕜 := ℂ), W.norm_map, ← hadj, inner_self_eq_norm_sq]
      ring
    refine ⟨?_, hd, ?_⟩
    · intro x
      apply ext_inner_right (𝕜 := ℂ)
      intro y
      rw [hadj, W.inner_map_map]
    · intro c x
      nlinarith [hd c x, sq_nonneg ‖c-W (S c)‖, norm_nonneg (c-W x)]
  · rintro ι _ ⟨k⟩ ⟨repair, hid, hr⟩
    have h := hr 0 k 1
    rw [hid] at h
    simpa [addSpike] using congrFun h k
