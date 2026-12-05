import OMAStatements.S_mo_410402
open OMA.S_mo_410402
open Set Real MeasureTheory

noncomputable def axm : Measure ℝ := volume.restrict (Icc (-1) 1)
noncomputable def aym : Measure ℝ := volume.restrict (Icc 0 1)

lemma area_integrable {g : Scalar} (hg : Continuous g) : Integrable g area := by
  rw [area, Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

lemma area_mem {g : Scalar} (hg : Continuous g) : MemLp g 2 area := by
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
  exact area_integrable (hg.pow 2)

lemma area_fubini (g : Scalar) (hg : Integrable g area) :
    (∫ z, g z ∂area) = ∫ x, (∫ s, g (x,s) ∂aym) ∂axm := by
  exact integral_prod g hg

lemma area_snd (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ z, g z.2 ∂area) = 2 * ∫ s in (0:ℝ)..1, g s := by
  rw [area_fubini (fun z => g z.2) (area_integrable (hg.comp continuous_snd)), intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_Icc_eq_integral_Ioc]
  norm_num [axm, aym]

lemma area_cs (g h : Scalar) (hg : MemLp g 2 area) (hh : MemLp h 2 area) :
    |∫ z, g z * h z ∂area| ≤ size g * size h := by
  have hc : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hga : MemLp (fun z => |g z|) 2 area := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hha : MemLp (fun z => |h z|) 2 area := by
    simpa only [Real.norm_eq_abs] using hh.norm
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall (fun z => abs_nonneg (g z)))
    (Filter.Eventually.of_forall (fun z => abs_nonneg (h z)))
    (by simpa using hga) (by simpa using hha)
  calc
    _ ≤ ∫ z, |g z * h z| ∂area := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := area) (fun z => g z * h z))
    _ ≤ _ := by
      simp only [abs_mul]
      convert hi using 1
      simp [size, Real.sqrt_eq_rpow, sq_abs]

lemma slice_deriv (φ : Scalar) (hφ : ContDiff ℝ 1 φ) (x s : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x,t)) (vertical φ (x,s)) s := by
  have ha : HasDerivAt (fun t : ℝ => (x,t)) ((0,1) : Plane) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact ((hφ.differentiable (by norm_num) (x,s)).hasFDerivAt.comp_hasDerivAt s ha)

lemma vcontinuous (φ : Scalar) (hφ : ContDiff ℝ 1 φ) : Continuous (vertical φ) := by
  unfold vertical
  exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma area_parts (w f : ℝ → ℝ) (hw : Continuous w) (hf : Continuous f)
    (hd : ∀ s, HasDerivAt w (-f s) s) (φ : Scalar) (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ x : ℝ, w 1 * φ (x,1) - w 0 * φ (x,0) = 0) :
    (∫ z, f z.2 * φ z ∂area) = ∫ z, w z.2 * vertical φ z ∂area := by
  rw [area_fubini (fun z => f z.2 * φ z) (area_integrable ((hf.comp continuous_snd).mul hφ.continuous)),
      area_fubini (fun z => w z.2 * vertical φ z) (area_integrable ((hw.comp continuous_snd).mul (vcontinuous φ hφ)))]
  apply integral_congr_ae
  filter_upwards [] with x
  have hc : Continuous (fun s : ℝ => φ (x,s)) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun s : ℝ => vertical φ (x,s)) :=
    (vcontinuous φ hφ).comp (continuous_const.prodMk continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => w s * φ (x,s))
    (f' := fun s : ℝ => -f s * φ (x,s) + w s * vertical φ (x,s))
    (a := 0) (b := 1)
    (fun s _ => (hd s).mul (slice_deriv φ hφ x s))
    (((hf.neg.mul hc).add (hw.mul hv)).intervalIntegrable 0 1)
  have hia : IntervalIntegrable (fun s => -f s * φ (x,s)) volume 0 1 :=
    (hf.neg.mul hc).intervalIntegrable 0 1
  have hib : IntervalIntegrable (fun s => w s * vertical φ (x,s)) volume 0 1 :=
    (hw.mul hv).intervalIntegrable 0 1
  rw [hb x, intervalIntegral.integral_add hia hib] at hi
  simp only [neg_mul, intervalIntegral.integral_neg] at hi
  simp only [aym, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  linarith

noncomputable def polyW (n : ℕ) (s : ℝ) : ℝ := 1 - s^(n+1) - (1-s)^(n+1)
noncomputable def polyV (n : ℕ) (s : ℝ) : ℝ :=
  s - s^(n+2) / ((n : ℝ)+2) + (1-s)^(n+2) / ((n : ℝ)+2)
noncomputable def polyF (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ)+1) * s^n - ((n : ℝ)+1) * (1-s)^n

lemma poly_vd (n : ℕ) (s : ℝ) : HasDerivAt (polyV n) (polyW n s) s := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have h : HasDerivAt (polyV n)
      (1 - (↑(n+2) : ℝ) * s^(n+2-1) * 1 / ((n : ℝ)+2) +
        (↑(n+2) : ℝ) * (1-s)^(n+2-1) * (0-1) / ((n : ℝ)+2)) s :=
    (((hasDerivAt_id s).sub (((hasDerivAt_id s).pow (n+2)).div_const
      ((n : ℝ)+2))).add ((((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow
      (n+2)).div_const ((n : ℝ)+2)))
  have he : n+2-1 = n+1 := by omega
  rw [he, Nat.cast_add, Nat.cast_ofNat] at h
  convert h using 2
  unfold polyW
  field_simp
  ring

lemma poly_wd (n : ℕ) (s : ℝ) : HasDerivAt (polyW n) (-polyF n s) s := by
  have h : HasDerivAt (polyW n)
      (0 - (↑(n+1) : ℝ) * s^(n+1-1) * 1 -
        (↑(n+1) : ℝ) * (1-s)^(n+1-1) * (0-1)) s :=
    (((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).pow (n+1))).sub
      (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow (n+1)))
  have he : n+1-1 = n := by omega
  rw [he, Nat.cast_add, Nat.cast_one] at h
  convert h using 2
  unfold polyF
  ring

lemma poly_vc (n : ℕ) : ContDiff ℝ 2 (polyV n) := by
  unfold polyV
  fun_prop

lemma poly_wc (n : ℕ) : Continuous (polyW n) := by
  unfold polyW
  fun_prop

lemma poly_fc (n : ℕ) : ContDiff ℝ 1 (polyF n) := by
  unfold polyF
  fun_prop

lemma poly_w0 (n : ℕ) : polyW n 0 = 0 := by
  simp [polyW, zero_pow (Nat.succ_ne_zero n)]

lemma poly_w1 (n : ℕ) : polyW n 1 = 0 := by
  simp [polyW, zero_pow (Nat.succ_ne_zero n)]

lemma poly_mean (n : ℕ) : (∫ s in (0:ℝ)..1, polyF n s) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun s _ => poly_wd n s)
    ((poly_fc n).continuous.neg.intervalIntegrable 0 1)
  simp only [poly_w0, poly_w1, sub_self, intervalIntegral.integral_neg, neg_eq_zero] at h
  exact h

lemma poly_int (n : ℕ) :
    (∫ s in (0:ℝ)..1, polyW n s) = 1 - 2 / ((n : ℝ) + 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => poly_vd n s) ((poly_wc n).intervalIntegrable 0 1)]
  simp [polyV, zero_pow (by omega : n + 2 ≠ 0)]
  ring

lemma poly_err (n : ℕ) : (size (fun z => polyW n z.2 - 1))^2 ≤
    8 / ((n : ℝ) + 2) := by
  let q : Scalar := fun z => polyW n z.2 - 1
  have hq : Continuous q := ((poly_wc n).comp continuous_snd).sub continuous_const
  have hi : (∫ z, 0 ∂area) ≤ ∫ z, (q z)^2 ∂area :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => le_rfl)
      (area_integrable (hq.pow 2)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  simp only [integral_zero] at hi
  change (size q)^2 ≤ _
  rw [size, Real.sq_sqrt hi]
  have hpt : ∀ s ∈ Icc (0:ℝ) 1, (polyW n s - 1)^2 ≤ 2 * (1 - polyW n s) := by
    intro s hs
    have ha : 0 ≤ s^(n+1) := pow_nonneg hs.1 _
    have hb : 0 ≤ (1-s)^(n+1) := pow_nonneg (by linarith [hs.2]) _
    have hc : s^(n+1) ≤ 1 := pow_le_one₀ hs.1 hs.2
    have hd : (1-s)^(n+1) ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    have he := mul_nonneg (add_nonneg ha hb)
      (show 0 ≤ 2 - (s^(n+1) + (1-s)^(n+1)) by linarith)
    simp only [polyW]
    nlinarith
  rw [show (∫ z, q z ^ 2 ∂area) = 2 * ∫ s in (0:ℝ)..1, (polyW n s - 1)^2 from
    area_snd _ (((poly_wc n).sub continuous_const).pow 2)]
  have hia : IntervalIntegrable (fun s => (polyW n s - 1)^2) volume 0 1 :=
    (((poly_wc n).sub continuous_const).pow 2).intervalIntegrable 0 1
  have hib : IntervalIntegrable (fun s => 2 * (1 - polyW n s)) volume 0 1 :=
    (continuous_const.mul (continuous_const.sub (poly_wc n))).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono_on zero_le_one hia hib hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((poly_wc n).intervalIntegrable 0 1), poly_int] at hm
  norm_num [intervalIntegral.integral_const] at hm
  rw [div_eq_mul_inv] at hm ⊢
  linarith

noncomputable def linearTest : Scalar := fun z => z.2 - 1

lemma linear_test : Test linearTest := by
  refine ⟨?_, fun _ _ => rfl, fun _ => ?_⟩
  · unfold linearTest
    fun_prop
  · simp [linearTest]

lemma linear_fderiv (z : Plane) :
    fderiv ℝ linearTest z = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  change fderiv ℝ (Prod.snd - fun _ : Plane => (1:ℝ)) z = _
  simpa only [sub_zero] using
    ((hasFDerivAt_snd (p := z)).sub (hasFDerivAt_const (1:ℝ) z)).fderiv

lemma linear_horizontal (z : Plane) : horizontal linearTest z = 0 := by
  rw [horizontal, linear_fderiv]
  rfl

lemma linear_vertical (z : Plane) : vertical linearTest z = 1 := by
  rw [vertical, linear_fderiv]
  rfl

lemma one_size : size (fun _ : Plane => 1) = sqrt 2 := by
  unfold size
  simp only [one_pow]
  rw [area_snd (fun _ => 1) continuous_const]
  norm_num [intervalIntegral.integral_const]

theorem OMA.solution : type_of% @OMA.S_mo_410402.main := by
  intro C hC
  let e : ℝ := 1 / (2*C)
  have he : 0 < e := by dsimp [e]; positivity
  have heC : C*e = 1/2 := by dsimp [e]; field_simp
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / e^2 + 4)
  have hnpos : 0 < (n : ℝ) + 2 := by positivity
  have he2 : 0 < e^2 := by positivity
  have hn4 : 4 ≤ (n : ℝ) + 2 := by
    linarith [div_pos (by norm_num : (0:ℝ) < 8) he2]
  have hsmall : size (fun z => polyW n z.2 - 1) ≤ e := by
    have hh : 8 / ((n : ℝ) + 2) ≤ e^2 := by
      apply (div_le_iff₀ hnpos).2
      have hh' : 8 < ((n : ℝ) + 2) * e^2 :=
        (div_lt_iff₀ he2).1 (by linarith)
      linarith
    have hs := (poly_err n).trans hh
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < size (fun z => polyW n z.2 - 1) + e by linarith)]
  have had : deriv (polyV n) = polyW n := funext fun s => (poly_vd n s).deriv
  refine ⟨polyF n, polyV n, e, he, poly_vc n, poly_fc n, poly_mean n, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [had, (poly_wd n s).deriv, neg_neg]
  · rw [had, poly_w0]
  · rw [had, poly_w1]
  · intro φ hφ hb
    let q : ℝ → ℝ := fun s => polyW n s - 1
    have hq : Continuous q := (poly_wc n).sub continuous_const
    have hqd (s : ℝ) : HasDerivAt q (-polyF n s) s :=
      (poly_wd n s).sub_const 1
    rw [area_parts q (polyF n) hq (poly_fc n).continuous hqd φ hφ.1
      (fun x => by rw [hφ.2.2 x, hb x, mul_zero, mul_zero, sub_zero])]
    exact (area_cs (fun z => q z.2) (vertical φ) (area_mem (hq.comp continuous_snd))
      (area_mem (vcontinuous φ hφ.1))).trans
      (mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _))
  · intro gx gy hg
    have hw := area_parts (polyW n) (polyF n) (poly_wc n) (poly_fc n).continuous
      (poly_wd n) linearTest linear_test.1 (fun _ => by simp [poly_w0, poly_w1])
    have hh := hg.2.2 linearTest linear_test
    simp only [linear_horizontal, linear_vertical, mul_zero, mul_one, zero_add] at hh hw
    rw [hw, area_snd _ (poly_wc n), poly_int] at hh
    have hlarge : 1 ≤ ∫ z, gy z ∂area := by
      rw [hh]
      have h : 2 / ((n : ℝ) + 2) ≤ 1/2 := by
        apply (div_le_iff₀ hnpos).2
        linarith
      linarith
    have hcs := area_cs gy (fun _ => 1) hg.2.1 (area_mem continuous_const)
    simp only [mul_one, one_size] at hcs
    have hl := hlarge.trans ((le_abs_self _).trans hcs)
    have hrt : sqrt (2:ℝ) < 2 := by
      have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg (2:ℝ)]
    rw [heC]
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (2:ℝ))
    linarith
