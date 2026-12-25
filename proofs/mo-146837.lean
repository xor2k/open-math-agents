import OMAStatements.S_mo_146837

open OMA.S_mo_146837 Filter Topology MeasureTheory

namespace OMA.P146837

theorem group (h b c k : ℝ) (E : ℝ → ℝ) (hb : 0 < b) (hc : 0 < c) : rg h b (rg h c E) k = rg h (b * c) E k := by
  simp only [rg]
  rw [Real.mul_rpow hb.le hc.le, mul_assoc, ← mul_assoc c b k, mul_comm c b]

theorem fixed (h : ℝ) (E : ℝ → ℝ) :
    (∀ b k, 0 < b → 0 < k → rg h b E k = E k) ↔ ∀ k, 0 < k → E k = E 1 * k ^ (-h) := by
  constructor
  · intro H k hk
    have h1 := H k 1 hk one_pos
    simp only [rg, mul_one] at h1
    rw [← h1, mul_right_comm, ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero, one_mul]
  · intro H b k hb hk
    simp only [rg]
    rw [H _ (mul_pos hb hk), H k hk, Real.mul_rpow hb.le hk.le]
    have : b ^ h * b ^ (-h) = 1 := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    linear_combination (E 1 * k ^ (-h)) * this

variable {C : ℝ} {F : ℝ → ℝ} {k₀ : ℝ}

theorem ii (hF : Forcing F k₀) (x y : ℝ) : IntervalIntegrable F volume x y :=
  (hF.2.2.1 x).symm.trans (hF.2.2.1 y)

theorem flux_split (hF : Forcing F k₀) (x y : ℝ) : flux F y = flux F x + ∫ q in x..y, F q :=
  (intervalIntegral.integral_add_adjacent_intervals (ii hF 0 x) (ii hF x y)).symm

theorem flux_mono (hF : Forcing F k₀) : Monotone (flux F) := by
  intro x y hxy
  rw [flux_split hF x y]
  have := intervalIntegral.integral_nonneg (μ := volume) hxy (fun q _ => hF.2.1 q)
  linarith

theorem flux_pos (hF : Forcing F k₀) {x : ℝ} (hx : k₀ ≤ x) : 0 < flux F x :=
  hF.2.2.2.trans_le (flux_mono hF hx)

theorem flux_nonneg (hF : Forcing F k₀) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ flux F x :=
  intervalIntegral.integral_nonneg hx fun q _ => hF.2.1 q

theorem rg_eq (h b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    rg h b (enSpec C F) k = C * (b ^ (h - 5 / 3) * flux F (b * k) ^ (2 / 3 : ℝ)) * k ^ (-(5 / 3) : ℝ) := by
  simp only [rg, enSpec]
  rw [Real.mul_rpow hb.le hk.le, sub_eq_add_neg, Real.rpow_add hb]
  ring

theorem scale_atTop {k : ℝ} (hk : 0 < k) : Tendsto (fun b : ℝ => b * k) atTop atTop :=
  tendsto_id.atTop_mul_const hk

theorem running (hC : 0 < C) (hF : Forcing F k₀) (k : ℝ) (hk : k₀ ≤ k) (hc : ContinuousAt F k) :
    HasDerivAt (fun s => Real.log (enSpec C F (Real.exp s)))
      (-(5 / 3) + 2 / 3 * (k * F k / flux F k)) (Real.log k) := by
  have hk0 : 0 < k := hF.1.trans_le hk
  have hP := flux_pos hF hk
  have hm : StronglyMeasurableAtFilter F (𝓝 k) volume := by
    refine ⟨Set.Ioc 0 (k + 1), Ioc_mem_nhds hk0 (by linarith), ?_⟩
    exact (hF.2.2.1 (k + 1)).1.aestronglyMeasurable
  have h1 : HasDerivAt (flux F) (F k) k :=
    intervalIntegral.integral_hasDerivAt_right (hF.2.2.1 k) hm hc
  have h2 : HasDerivAt (fun s => flux F (Real.exp s)) (F k * k) (Real.log k) := by
    have h3 := Real.hasDerivAt_exp (Real.log k)
    rw [Real.exp_log hk0] at h3
    have h1' : HasDerivAt (flux F) (F k) (Real.exp (Real.log k)) := by rwa [Real.exp_log hk0]
    exact h1'.comp (Real.log k) h3
  have h4 := h2.log (by rw [Real.exp_log hk0]; exact hP.ne')
  have h5 := ((h4.const_mul (2 / 3 : ℝ)).add ((hasDerivAt_id (Real.log k)).const_mul (-(5 / 3) : ℝ))).const_add
    (Real.log C)
  have h6 : ∀ᶠ s in 𝓝 (Real.log k), 0 < flux F (Real.exp s) := by
    apply h2.continuousAt.eventually_const_lt
    simp only [Real.exp_log hk0]; exact hP
  have h7 := h5.congr_of_eventuallyEq (f₁ := fun s => Real.log (enSpec C F (Real.exp s))) (by
    filter_upwards [h6] with s hs
    simp only [enSpec, Pi.add_apply, id]
    rw [Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hs _)).ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs, Real.log_rpow (Real.exp_pos s),
      Real.log_exp]
    ring)
  refine h7.congr_deriv ?_
  rw [Real.exp_log hk0]
  ring

theorem band (hF : Forcing F k₀) (k₁ : ℝ) (h : ∀ q, k₁ ≤ q → F q = 0) (b k : ℝ) (hb : 0 < b) (hk : 0 < k)
    (hbk : k₁ ≤ b * k) :
    rg (5 / 3) b (enSpec C F) k = C * flux F k₁ ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ) := by
  rw [rg_eq _ _ _ hb hk, sub_self, Real.rpow_zero, one_mul, flux_split hF k₁ (b * k)]
  have : ∫ q in k₁..b * k, F q = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro q hq
      rw [Set.uIcc_of_le hbk] at hq
      exact h q hq.1
  rw [this, add_zero]

theorem flux_lim (hi : IntegrableOn F (Set.Ioi 0)) : Tendsto (flux F) atTop (𝓝 (∫ q in Set.Ioi 0, F q)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

theorem total_pos (hF : Forcing F k₀) (hi : IntegrableOn F (Set.Ioi 0)) : 0 < ∫ q in Set.Ioi 0, F q := by
  refine hF.2.2.2.trans_le (ge_of_tendsto (flux_lim hi) ?_)
  filter_upwards [eventually_ge_atTop k₀] with x hx
  exact flux_mono hF hx

theorem finite_lim (hi : IntegrableOn F (Set.Ioi 0)) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun b => rg (5 / 3) b (enSpec C F) k) atTop
        (𝓝 (C * (∫ q in Set.Ioi 0, F q) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ))) := by
  have h1 := (((flux_lim hi).comp (scale_atTop hk)).rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))).const_mul C
  refine (h1.mul_const (k ^ (-(5 / 3) : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [rg_eq _ _ _ hb hk, sub_self, Real.rpow_zero, one_mul]
  rfl

theorem flux_top (hF : Forcing F k₀) (hi : ¬ IntegrableOn F (Set.Ioi 0)) : Tendsto (flux F) atTop atTop := by
  rcases tendsto_atTop_of_monotone (flux_mono hF) with h | ⟨l, hl⟩
  · exact h
  · exfalso
    apply hi
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto l 0 (b := id) (l := atTop) (fun x => ?_) tendsto_id ?_
    · exact (hF.2.2.1 x).1
    · simp only [Real.norm_of_nonneg (hF.2.1 _)]
      exact hl

theorem infinite_lim' (hC : 0 < C) (hf : Tendsto (flux F) atTop atTop) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun b => rg (5 / 3) b (enSpec C F) k) atTop atTop := by
  have h1 := (((tendsto_rpow_atTop (y := (2 / 3 : ℝ)) (by norm_num)).comp (hf.comp (scale_atTop hk))).const_mul_atTop
    hC).atTop_mul_const (Real.rpow_pos_of_pos hk (-(5 / 3) : ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [rg_eq _ _ _ hb hk, sub_self, Real.rpow_zero, one_mul]
  rfl

section tail
variable {a y : ℝ}

theorem tail_int (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-y)) (hy : 1 < y) :
    IntegrableOn F (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hF.1.le]
  refine (hF.2.2.1 k₀).1.union ?_
  have h1 : IntegrableOn (fun q => a * q ^ (-y)) (Set.Ioi k₀) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -y) (by linarith) hF.1).const_mul a
  exact h1.congr_fun (fun q hq => (h q (le_of_lt hq)).symm) measurableSet_Ioi

theorem tail_flux (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-y)) {x : ℝ} (hx : k₀ ≤ x) :
    flux F x = flux F k₀ + a * ∫ q in k₀..x, q ^ (-y) := by
  rw [flux_split hF k₀ x, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le hx] at hq
  exact h q hq.1

theorem tail_low (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-y)) (hy : y < 1) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun b => rg (5 / 3 - 2 / 3 * (1 - y)) b (enSpec C F) k) atTop
      (𝓝 (C * (a / (1 - y)) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3 - 2 / 3 * (1 - y))))) := by
  have hy' : 0 < 1 - y := by linarith
  have h1 : Tendsto (fun x => flux F x * x ^ (-(1 - y))) atTop (𝓝 (a / (1 - y))) := by
    have h2 := ((tendsto_rpow_neg_atTop hy').const_mul (flux F k₀ - a / (1 - y) * k₀ ^ (1 - y))).add_const (a / (1 - y))
    rw [mul_zero, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with x hx
    have hx0 : 0 < x := hF.1.trans_le hx
    rw [tail_flux hF h hx, integral_rpow (Or.inl (by linarith)), show -y + 1 = 1 - y by ring]
    have : x ^ (1 - y) * x ^ (-(1 - y)) = 1 := by rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    linear_combination (-(a / (1 - y))) * this
  have h2 := (((h1.comp (scale_atTop hk)).rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))).const_mul C).mul_const
    (k ^ (-(5 / 3 - 2 / 3 * (1 - y))))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hbk := mul_pos hb hk
  rw [rg_eq _ _ _ hb hk]
  simp only [Function.comp]
  rw [Real.mul_rpow (flux_nonneg hF hbk.le) (Real.rpow_nonneg hbk.le _), ← Real.rpow_mul hbk.le,
    Real.mul_rpow hb.le hk.le]
  have e1 : k ^ (-(1 - y) * (2 / 3)) * k ^ (-(5 / 3 - 2 / 3 * (1 - y))) = k ^ (-(5 / 3) : ℝ) := by
    rw [← Real.rpow_add hk]; congr 1; ring
  have e2 : b ^ (-(1 - y) * (2 / 3)) = b ^ (5 / 3 - 2 / 3 * (1 - y) - 5 / 3) := by congr 1; ring
  rw [e2]
  linear_combination (C * flux F (b * k) ^ (2 / 3 : ℝ) * b ^ (5 / 3 - 2 / 3 * (1 - y) - 5 / 3)) * e1

theorem log_flux (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1 : ℝ))) {x : ℝ} (hx : k₀ ≤ x) :
    flux F x = flux F k₀ - a * Real.log k₀ + a * Real.log x := by
  have hx0 : 0 < x := hF.1.trans_le hx
  rw [tail_flux hF h hx]
  simp only [Real.rpow_neg_one]
  rw [integral_inv_of_pos hF.1 hx0, Real.log_div hx0.ne' hF.1.ne']
  ring

theorem ev (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1 : ℝ))) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ b in atTop, 1 < b ∧ k₀ ≤ b * k ∧
      flux F (b * k) = flux F k₀ - a * Real.log k₀ + a * Real.log k + a * Real.log b := by
  filter_upwards [eventually_gt_atTop 1, (scale_atTop hk).eventually_ge_atTop k₀] with b hb hbk
  refine ⟨hb, hbk, ?_⟩
  rw [log_flux hF h hbk, Real.log_mul (by linarith) hk.ne']
  ring

theorem tail_log (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1 : ℝ))) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun b => rg (5 / 3) b (enSpec C F) k / Real.log b ^ (2 / 3 : ℝ)) atTop
      (𝓝 (C * a ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ))) := by
  have h1 : Tendsto (fun b => flux F (b * k) / Real.log b) atTop (𝓝 a) := by
    have h2 := (Real.tendsto_log_atTop.const_div_atTop (flux F k₀ - a * Real.log k₀ + a * Real.log k)).add_const a
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [ev hF h hk] with b hb
    have := Real.log_pos hb.1
    rw [hb.2.2]
    field_simp
  have h2 := ((h1.rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))).const_mul C).mul_const (k ^ (-(5 / 3) : ℝ))
  refine h2.congr' ?_
  filter_upwards [ev hF h hk] with b hb
  have hb0 : 0 < b := by linarith [hb.1]
  rw [rg_eq _ _ _ hb0 hk, sub_self, Real.rpow_zero, one_mul,
    Real.div_rpow (flux_pos hF hb.2.1).le (Real.log_pos hb.1).le]
  ring

theorem no_fixed (hC : 0 < C) (ha : 0 < a) (hF : Forcing F k₀) (h : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1 : ℝ)))
    (s k L : ℝ) (hk : 0 < k) (hL : L ≠ 0) : ¬ Tendsto (fun b => rg s b (enSpec C F) k) atTop (𝓝 L) := by
  intro hT
  rcases le_or_gt (5 / 3) s with hs | hs
  · have hf : Tendsto (flux F) atTop atTop := by
      refine (tendsto_atTop_add_const_left atTop (flux F k₀ - a * Real.log k₀)
        (Real.tendsto_log_atTop.const_mul_atTop ha)).congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with x hx
      rw [log_flux hF h hx]
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ (infinite_lim' hC hf k hk)) L hT
    filter_upwards [ev hF h hk] with b hb
    have hb0 : 0 < b := by linarith [hb.1]
    rw [rg_eq _ _ _ hb0 hk, rg_eq _ _ _ hb0 hk, sub_self, Real.rpow_zero]
    have h1 : 1 ≤ b ^ (s - 5 / 3) := Real.one_le_rpow hb.1.le (by linarith)
    have h2 := Real.rpow_nonneg (flux_pos hF hb.2.1).le (2 / 3 : ℝ)
    have h3 := Real.rpow_nonneg hk.le (-(5 / 3) : ℝ)
    gcongr
  · set ε : ℝ := 3 / 2 * (5 / 3 - s) with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have h1 : Tendsto (fun b => b ^ (-ε) * flux F (b * k)) atTop (𝓝 0) := by
      have h2 := ((tendsto_rpow_neg_atTop hε0).const_mul (flux F k₀ - a * Real.log k₀ + a * Real.log k)).add
        ((isLittleO_log_rpow_atTop hε0).tendsto_div_nhds_zero.const_mul a)
      rw [mul_zero, mul_zero, add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [ev hF h hk] with b hb
      have hb0 : 0 < b := by linarith [hb.1]
      rw [hb.2.2, div_eq_mul_inv, ← Real.rpow_neg hb0.le]
      ring
    have h2 := ((h1.rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))).const_mul C).mul_const (k ^ (-(5 / 3) : ℝ))
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul] at h2
    refine hL (tendsto_nhds_unique hT (h2.congr' ?_))
    filter_upwards [ev hF h hk] with b hb
    have hb0 : 0 < b := by linarith [hb.1]
    rw [rg_eq _ _ _ hb0 hk, Real.mul_rpow (Real.rpow_nonneg hb0.le _) (flux_pos hF hb.2.1).le, ← Real.rpow_mul hb0.le]
    congr 4
    rw [hε]; ring

end tail

end OMA.P146837

open OMA.P146837

theorem OMA.solution : type_of% @OMA.S_mo_146837.main := by
  refine ⟨group, fixed, ?_⟩
  intro C F k₀ hC hF
  refine ⟨running hC hF, fun k₁ h b k hb hk _ hbk => band hF k₁ h b k hb hk hbk, total_pos hF,
    fun hi k hk => finite_lim hi k hk, fun hi k hk => infinite_lim' hC (flux_top hF hi) k hk, ?_⟩
  intro a y ha h
  refine ⟨tail_int hF h, tail_low hF h, ?_⟩
  rintro rfl
  exact ⟨tail_log hF h, no_fixed hC ha hF h⟩
