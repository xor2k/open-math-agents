import OMAStatements.S_mo_273396

open OMA.S_mo_273396

theorem OMA.solution : type_of% @OMA.S_mo_273396.main := by
  let e : ℝ → ℝ × ℝ := fun t => (-Real.sin (Real.pi * t), Real.cos (Real.pi * t))
  have trig : ∀ t : ℝ, Real.cos (2 * Real.pi * t) = Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2 ∧
      Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
    intro t
    rw [mul_assoc, Real.cos_two_mul', Real.sin_two_mul]
    exact ⟨rfl, rfl⟩
  have frame : IsFrame e := by
    refine ⟨?_, fun t => ?_⟩
    · apply Continuous.prodMk
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · have h := Real.sin_sq_add_cos_sq (Real.pi * t)
      refine ⟨by simp only [e]; linear_combination h, ?_⟩
      simp only [hess, e, (trig t).1, (trig t).2]
      linear_combination (-(Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 + 1)) * h
  have flip : ∀ v, IsFrame v → v 1 = -v 0 := by
    intro v hv
    let g : ℝ → ℝ := fun t => (v t).1 * (e t).1 + (v t).2 * (e t).2
    have gc : Continuous g :=
      (hv.1.fst.mul frame.1.fst).add (hv.1.snd.mul frame.1.snd)
    have key : ∀ t, g t ^ 2 = 1 ∧ (v t).1 = g t * (e t).1 ∧ (v t).2 = g t * (e t).2 := by
      intro t
      obtain ⟨h1, h2⟩ := hv.2 t
      have h := Real.sin_sq_add_cos_sq (Real.pi * t)
      simp only [hess, (trig t).1, (trig t).2] at h2
      set s := Real.sin (Real.pi * t) with hs
      set c := Real.cos (Real.pi * t) with hc
      set x := (v t).1 with hx
      set y := (v t).2 with hy
      have hg : g t = -x * s + y * c := by
        simp only [g, e, ← hs, ← hc, ← hx, ← hy]
        ring
      have hsum : (x * c + y * s) ^ 2 + (-x * s + y * c) ^ 2 = 1 := by
        linear_combination (x ^ 2 + y ^ 2) * h + h1
      have hdiff : (x * c + y * s) ^ 2 - (-x * s + y * c) ^ 2 = -1 := by
        linear_combination h2
      have hp : x * c + y * s = 0 := by
        have : (x * c + y * s) ^ 2 = 0 := by linear_combination (hsum + hdiff) / 2
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨?_, ?_, ?_⟩
      · rw [hg]
        linear_combination (hsum - hdiff) / 2
      · rw [hg]
        simp only [e, ← hs]
        linear_combination (-x) * h + c * hp
      · rw [hg]
        simp only [e, ← hc]
        linear_combination (-y) * h + s * hp
    have same : g 1 = g 0 := by
      have nz : ∀ t, g t ≠ 0 := by
        intro t h0
        have := (key t).1
        rw [h0] at this
        norm_num at this
      have pm : ∀ t, g t = 1 ∨ g t = -1 := fun t => sq_eq_one_iff.mp (key t).1
      rcases pm 0 with a | a <;> rcases pm 1 with b | b
      · rw [a, b]
      · exfalso
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) gc.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) by rw [a, b]; norm_num)
        exact nz t ht
      · exfalso
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) gc.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) by rw [a, b]; norm_num)
        exact nz t ht
      · rw [a, b]
    have e1 : e 1 = -e 0 := by
      simp [e]
    apply Prod.ext
    · rw [(key 1).2.1, Prod.fst_neg, (key 0).2.1, same, e1, Prod.fst_neg]
      ring
    · rw [(key 1).2.2, Prod.snd_neg, (key 0).2.2, same, e1, Prod.snd_neg]
      ring
  refine ⟨fun p => ?_, ⟨e, frame⟩, flip, ?_⟩
  · simp [hess, Real.cos_two_pi, Real.sin_two_pi]
  · rintro ⟨v, hv, hper⟩
    have h := flip v hv
    rw [hper] at h
    have a : (v 0).1 = 0 := by
      have := congrArg Prod.fst h
      simp only [Prod.fst_neg] at this
      linarith
    have b : (v 0).2 = 0 := by
      have := congrArg Prod.snd h
      simp only [Prod.snd_neg] at this
      linarith
    have := (hv.2 0).1
    rw [a, b] at this
    norm_num at this
