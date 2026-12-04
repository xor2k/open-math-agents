import OMAStatements.S_mo_409099
open OMA.S_mo_409099
open Filter Topology

lemma mo409099_mularg (f : ℝ → ℝ) (r x : ℝ) :
    deriv (fun t => f (r * t)) x = r * deriv f (r * x) := by
  by_cases hr : r = 0
  · subst r
    simp
  have hmul (c a : ℝ) : HasDerivAt (fun t : ℝ => c * t) c a := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id a).const_mul c
  by_cases hf : DifferentiableAt ℝ f (r * x)
  · simpa only [Function.comp_def, mul_comm (deriv f (r * x)) r] using
      (hf.hasDerivAt.comp x (hmul r x)).deriv
  · have hh : ¬ DifferentiableAt ℝ (fun t => f (r * t)) x := by
      intro hd
      have hi : r⁻¹ * (r * x) = x := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      have hd' : DifferentiableAt ℝ (fun t => f (r * t)) (r⁻¹ * (r * x)) := by
        rwa [hi]
      have hc := hd'.comp (r * x) (hmul r⁻¹ (r * x)).differentiableAt
      apply hf
      simpa only [Function.comp_def, ← mul_assoc, mul_inv_cancel₀ hr, one_mul] using hc
    rw [deriv_zero_of_not_differentiableAt hh, deriv_zero_of_not_differentiableAt hf, mul_zero]

lemma mo409099_second (f : ℝ → ℝ) (r A : ℝ) :
    deriv (deriv (fun t => f (r * t) / A)) 0 = r ^ 2 * deriv (deriv f) 0 / A := by
  have hd : deriv (fun t => f (r * t) / A) = fun t => (r * deriv f (r * t)) / A := by
    funext t
    rw [deriv_div_const, mo409099_mularg]
  rw [hd, deriv_div_const, deriv_const_mul_field, mo409099_mularg, mul_zero]
  ring

lemma mo409099_lap {N : ℕ} (f : Space N → ℝ) (z x : Space N) (r A : ℝ) :
    lap (scaled f z r A) x = r ^ 2 * lap f (zoom z r x) / A := by
  unfold lap
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hline (t : ℝ) :
      zoom z r (x + t • Pi.single i 1) = zoom z r x + (r * t) • Pi.single i 1 := by
    simp only [zoom, smul_add, smul_smul, add_assoc]
  simpa only [scaled, hline] using
    mo409099_second (fun t : ℝ => f (zoom z r x + t • Pi.single i 1)) r A

lemma mo409099_nonlinear (y w r A B C e d : ℝ)
    (hy : 0 ≤ y) (hw : 0 ≤ w) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    r ^ 2 * (y ^ e * w ^ d) / C = coeff r A B C e d * (y / A) ^ e * (w / B) ^ d := by
  rw [Real.div_rpow hy hA.le, Real.div_rpow hw hB.le]
  unfold coeff
  have ha := (Real.rpow_pos_of_pos hA e).ne'
  have hb := (Real.rpow_pos_of_pos hB d).ne'
  field_simp [ha, hb, hC.ne']

lemma mo409099_coeff (M w a b c p q : ℝ) (hM : 0 < M) :
    coeff (M ^ w) (M ^ a) (M ^ b) (M ^ c) p q = M ^ (w * 2 + a * p + b * q - c) := by
  unfold coeff
  rw [← Real.rpow_two]
  simp only [← Real.rpow_mul hM.le, ← Real.rpow_add hM, ← Real.rpow_sub hM]

lemma mo409099_lim (a : ℝ) (ha : a < 0) :
    Tendsto (fun x : ℝ => x ^ a) atTop (𝓝 0) := by
  first
  | simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ha)
  | exact tendsto_rpow_neg_atTop ha
  | have hx : Tendsto (fun x : ℝ => x ^ (-a)) atTop atTop := by
      first
      | exact Real.tendsto_rpow_atTop (neg_pos.mpr ha)
      | exact tendsto_rpow_atTop (neg_pos.mpr ha)
    have h := tendsto_inv_atTop_zero.comp hx
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change (x ^ (-a))⁻¹ = x ^ a
    rw [← Real.rpow_neg hx, neg_neg]

theorem OMA.solution : type_of% @OMA.S_mo_409099.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N Ω u v p q s t h z r A B hr hA hB U V x hx
    obtain ⟨hu, hv, huEq, hvEq⟩ := h (zoom z r x) hx
    constructor
    · calc
        -lap U x = r ^ 2 * (-lap u (zoom z r x)) / A := by
          change -lap (scaled u z r A) x = _
          rw [mo409099_lap]
          ring
        _ = _ := by
          rw [huEq]
          exact mo409099_nonlinear _ _ _ _ _ _ _ _ hu.le hv.le hA hB hA
    · calc
        -lap V x = r ^ 2 * (-lap v (zoom z r x)) / B := by
          change -lap (scaled v z r B) x = _
          rw [mo409099_lap]
          ring
        _ = _ := by
          rw [hvEq]
          exact mo409099_nonlinear _ _ _ _ _ _ _ _ hu.le hv.le hA hB hB
  · intro p q s t hst T hT hTop r
    have hc (m : ℕ) (e d : ℝ) :
        coeff (r m) (T m) (T m) (T m) e d = T m ^ (e + d - (p + q)) := by
      change coeff (T m ^ (-(p + q - 1) / 2)) (T m) (T m) (T m) e d = _
      have he : (-(p + q - 1) / 2) * 2 + 1 * e + 1 * d - 1 = e + d - (p + q) := by
        ring
      have hh := mo409099_coeff (T m) (-(p + q - 1) / 2) 1 1 1 e d (hT m)
      rw [he] at hh
      simpa only [Real.rpow_one] using hh
    constructor
    · intro m
      rw [hc m p q, hc m s t, sub_self, Real.rpow_zero]
      exact ⟨rfl, rfl⟩
    · simp only [hc]
      exact (mo409099_lim _ (sub_neg.mpr hst)).comp hTop
  · intro N p q hp
    refine ⟨fun _ => 0, fun _ => 1, by norm_num, ?_⟩
    intro x
    have hp0 : p ≠ 0 := by linarith
    norm_num [lap, Real.zero_rpow hp0]
  · intro p q s t D hD a b M hM
    have haEq : (-1 : ℝ) * 2 + a * p + b * q - a = 0 := by
      dsimp only [a, b]
      field_simp [hD]
      dsimp only [D]
      ring
    have hbEq : (-1 : ℝ) * 2 + a * s + b * t - b = 0 := by
      dsimp only [a, b]
      field_simp [hD]
      dsimp only [D]
      ring
    have hInv : M⁻¹ = M ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hM.le, Real.rpow_one]
    constructor
    · constructor
      · rw [hInv, mo409099_coeff _ _ _ _ _ _ _ hM, haEq, Real.rpow_zero]
      · rw [hInv, mo409099_coeff _ _ _ _ _ _ _ hM, hbEq, Real.rpow_zero]
    · intro ha hb u v hu hv
      have hpow (c : ℝ) (hc : 0 < c) : (M ^ c) ^ (1 / c) = M := by
        rw [← Real.rpow_mul hM.le, show c * (1 / c) = 1 by field_simp, Real.rpow_one]
      rw [Real.div_rpow hu (Real.rpow_nonneg hM.le _),
        Real.div_rpow hv (Real.rpow_nonneg hM.le _), hpow a ha, hpow b hb, add_div]
