import OMAStatements.S_mo_212089

namespace OMA.S_mo_212089.Helper

lemma calabiF'_pos {m : ℕ} {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < calabiF' m a s := by
  unfold calabiF'
  exact Real.rpow_pos_of_pos (add_pos ha (Real.exp_pos s)) _

lemma calabiF''_pos {m : ℕ} {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < calabiF'' m a s := by
  unfold calabiF''
  have h1 : 0 < (m : ℝ) + 1 := by positivity
  have h2 : 0 < (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (add_pos ha (Real.exp_pos s)) _
  exact div_pos (Real.exp_pos s) (mul_pos h1 h2)

lemma calabiF'_hasDerivAt {m : ℕ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (calabiF' m a) (calabiF'' m a s) s := by
  have hx : 0 < a + Real.exp s := add_pos ha (Real.exp_pos s)
  have h1 : HasDerivAt (fun x => a + Real.exp x) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_add a
  have h2 := h1.rpow_const (p := (1 : ℝ) / ((m : ℝ) + 1)) (Or.inl (ne_of_gt hx))
  have hfun : calabiF' m a = fun x => (a + Real.exp x) ^ ((1:ℝ) / ((m:ℝ)+1)) := rfl
  rw [hfun]
  convert h2 using 1
  unfold calabiF''
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (1 : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [hexp, Real.rpow_neg (le_of_lt hx)]
  have hpow : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hx _)
  field_simp

lemma calabiF_ode {m : ℕ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1) := by
  unfold calabiF' calabiF''
  have hx : 0 < a + Real.exp s := add_pos ha (Real.exp_pos s)
  have hpow : ((a + Real.exp s) ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ m =
      (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx)]
    congr 1
    ring
  rw [hpow]
  have hr : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hx _)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hexp : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  exact hexp

lemma calabiF''_ge_const {m : ℕ} {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    1 / (((m : ℝ) + 1) * (a + 1)) ≤ calabiF'' m a s := by
  unfold calabiF''
  have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hx1 : 1 ≤ a + Real.exp s := by linarith
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hle1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm1]
    linarith
  have hr1 : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ a + Real.exp s := by
    conv_rhs => rw [← Real.rpow_one (a + Real.exp s)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hle1
  have hr2 : a + Real.exp s ≤ (a + 1) * Real.exp s := by nlinarith
  have hr : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ (a + 1) * Real.exp s :=
    le_trans hr1 hr2
  have hden : ((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤
      ((m : ℝ) + 1) * ((a + 1) * Real.exp s) :=
    mul_le_mul_of_nonneg_left hr (le_of_lt hm1)
  have hpos_den : 0 < ((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) :=
    mul_pos hm1 (Real.rpow_pos_of_pos (add_pos ha (Real.exp_pos s)) _)
  have hdiv : Real.exp s / (((m : ℝ) + 1) * ((a + 1) * Real.exp s)) ≤
      Real.exp s / (((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1))) :=
    div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos s)) hpos_den hden
  refine le_trans (le_of_eq ?_) hdiv
  have hexp_ne : Real.exp s ≠ 0 := ne_of_gt (Real.exp_pos s)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1
  have ha1_ne : a + 1 ≠ 0 := by linarith
  field_simp

lemma calabiF''_sqrt_unbounded {m : ℕ} {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
  set c : ℝ := 1 / (((m : ℝ) + 1) * (a + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  set S : ℝ := max 1 ((M + 1) / Real.sqrt c) with hSdef
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨S, hS, ?_⟩
  have hcont : Continuous (fun s => Real.sqrt (calabiF'' m a s)) := by
    refine Continuous.sqrt ?_
    unfold calabiF''
    refine Real.continuous_exp.div ?_ ?_
    · exact continuous_const.mul ((continuous_const.add Real.continuous_exp).rpow_const fun x =>
        Or.inl (ne_of_gt (add_pos ha (Real.exp_pos x))))
    · intro x
      exact ne_of_gt (mul_pos (by positivity)
        (Real.rpow_pos_of_pos (add_pos ha (Real.exp_pos x)) _))
  have hint : IntervalIntegrable (fun s => Real.sqrt (calabiF'' m a s)) MeasureTheory.volume 0 S :=
    hcont.intervalIntegrable 0 S
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hS)
    (intervalIntegrable_const (c := Real.sqrt c)) hint (fun s hs =>
      Real.sqrt_le_sqrt (calabiF''_ge_const ha hs.1))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hMS : M + 1 ≤ S * Real.sqrt c := by
    have h1 : (M + 1) / Real.sqrt c ≤ S := le_max_right _ _
    exact (div_le_iff₀ hsc).mp h1
  linarith

lemma ode2 {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    (calabiF' 2 a (Real.log (r * Complex.normSq w))) ^ 2 *
      calabiF'' 2 a (Real.log (r * Complex.normSq w)) = r * Complex.normSq w / 3 := by
  have hnw : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have harg : 0 < r * Complex.normSq w := mul_pos hr hnw
  have hode := calabiF_ode (m := 2) ha (Real.log (r * Complex.normSq w))
  rw [Real.exp_neg, Real.exp_log harg] at hode
  have hne : r * Complex.normSq w ≠ 0 := ne_of_gt harg
  push_cast at hode
  field_simp at hode
  linarith

noncomputable def G2 (p q ρ : ℝ) (z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    (!![3 * (p:ℂ) * ((ρ:ℂ) - star z₁ * z₁) / (ρ:ℂ) ^ 2, 3 * (p:ℂ) * (-(star z₁ * z₂)) / (ρ:ℂ) ^ 2, 0;
       3 * (p:ℂ) * (-(star z₂ * z₁)) / (ρ:ℂ) ^ 2, 3 * (p:ℂ) * ((ρ:ℂ) - star z₂ * z₂) / (ρ:ℂ) ^ 2, 0;
       0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j +
    (q:ℂ) * (![3 * star z₁ / (ρ:ℂ), 3 * star z₂ / (ρ:ℂ), w⁻¹] : Fin 3 → ℂ) i *
      star ((![3 * star z₁ / (ρ:ℂ), 3 * star z₂ / (ρ:ℂ), w⁻¹] : Fin 3 → ℂ) j)

lemma cp2_eq (a : ℝ) (z₁ z₂ w : ℂ) : localCP2Metric a z₁ z₂ w =
    G2 (calabiF' 2 a (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 * Complex.normSq w)))
      (calabiF'' 2 a (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 * Complex.normSq w)))
      (1 + Complex.normSq z₁ + Complex.normSq z₂) z₁ z₂ w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def G11 (p q ρ₁ ρ₂ : ℝ) (z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    (!![2 * (p:ℂ) / (ρ₁:ℂ) ^ 2, 0, 0;
       0, 2 * (p:ℂ) / (ρ₂:ℂ) ^ 2, 0;
       0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j +
    (q:ℂ) * (![2 * star z₁ / (ρ₁:ℂ), 2 * star z₂ / (ρ₂:ℂ), w⁻¹] : Fin 3 → ℂ) i *
      star ((![2 * star z₁ / (ρ₁:ℂ), 2 * star z₂ / (ρ₂:ℂ), w⁻¹] : Fin 3 → ℂ) j)

lemma cp11_eq (a : ℝ) (z₁ z₂ w : ℂ) : localCP1CP1Metric a z₁ z₂ w =
    G11 (calabiF' 2 a (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 * Complex.normSq w)))
      (calabiF'' 2 a (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 * Complex.normSq w)))
      (1 + Complex.normSq z₁) (1 + Complex.normSq z₂) z₁ z₂ w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma G2_herm (p q ρ : ℝ) (z₁ z₂ w : ℂ) (i j : Fin 3) :
    star (G2 p q ρ z₁ z₂ w i j) = G2 p q ρ z₁ z₂ w j i := by
  fin_cases i <;> fin_cases j <;>
    simp [G2, map_ofNat] <;> ring

lemma G11_herm (p q ρ₁ ρ₂ : ℝ) (z₁ z₂ w : ℂ) (i j : Fin 3) :
    star (G11 p q ρ₁ ρ₂ z₁ z₂ w i j) = G11 p q ρ₁ ρ₂ z₁ z₂ w j i := by
  fin_cases i <;> fin_cases j <;>
    simp [G11, map_ofNat] <;> ring

lemma G2_det (p q ρ : ℝ) (z₁ z₂ w : ℂ) (hw : w ≠ 0)
    (hρ : ρ = 1 + Complex.normSq z₁ + Complex.normSq z₂) (hρ0 : ρ ≠ 0)
    (hode : p ^ 2 * q = ρ ^ 3 * Complex.normSq w / 3) :
    (G2 p q ρ z₁ z₂ w).det = 3 := by
  have hρc : (ρ:ℂ) = 1 + (starRingEnd ℂ) z₁ * z₁ + (starRingEnd ℂ) z₂ * z₂ := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, hρ]; push_cast; ring
  have hodec : (p:ℂ) ^ 2 * q = (ρ:ℂ) ^ 3 * ((starRingEnd ℂ) w * w) / 3 := by
    rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast hode
  have hρ0c : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ0
  have hwc : (starRingEnd ℂ) w ≠ 0 := by simpa using hw
  rw [Matrix.det_fin_three]
  simp [G2]
  field_simp
  linear_combination 3 * (ρ:ℂ) * hodec + 3 * (q:ℂ) * (p:ℂ) ^ 2 * (ρ:ℂ) * hρc

lemma G11_det (p q ρ₁ ρ₂ : ℝ) (z₁ z₂ w : ℂ) (hw : w ≠ 0)
    (hρ0 : ρ₁ ≠ 0) (hρ0' : ρ₂ ≠ 0)
    (hode : p ^ 2 * q = ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w / 3) :
    (G11 p q ρ₁ ρ₂ z₁ z₂ w).det = 4 / 3 := by
  have hodec : (p:ℂ) ^ 2 * q = (ρ₁:ℂ) ^ 2 * (ρ₂:ℂ) ^ 2 * ((starRingEnd ℂ) w * w) / 3 := by
    rw [← Complex.normSq_eq_conj_mul_self]; exact_mod_cast hode
  have hρ0c : (ρ₁:ℂ) ≠ 0 := by exact_mod_cast hρ0
  have hρ0c' : (ρ₂:ℂ) ≠ 0 := by exact_mod_cast hρ0'
  have hwc : (starRingEnd ℂ) w ≠ 0 := by simpa using hw
  rw [Matrix.det_fin_three]
  simp [G11]
  field_simp
  linear_combination 12 * hodec

lemma quad_re (c : ℝ) (u v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * ((c : ℂ) * u i * star (u j)) * v j) =
      ((c * Complex.normSq (∑ i : Fin 3, star (u i) * v i) : ℝ) : ℂ) := by
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Fin.sum_univ_three, map_add, map_mul, Complex.star_def, Complex.conj_conj]
  ring

lemma G2_quad (p q ρ : ℝ) (z₁ z₂ w : ℂ) (v : Fin 3 → ℂ)
    (hρ : ρ = 1 + Complex.normSq z₁ + Complex.normSq z₂) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * G2 p q ρ z₁ z₂ w i j * v j) =
      (((3 * p / ρ ^ 2) * (Complex.normSq (v 0) + Complex.normSq (v 1) +
        Complex.normSq (v 0 * star z₂ - v 1 * star z₁)) +
      q * Complex.normSq (∑ i : Fin 3, star ((![3 * star z₁ / (ρ:ℂ), 3 * star z₂ / (ρ:ℂ), w⁻¹] : Fin 3 → ℂ) i) * v i) : ℝ) : ℂ) := by
  have hρc : (ρ:ℂ) = 1 + (starRingEnd ℂ) z₁ * z₁ + (starRingEnd ℂ) z₂ * z₂ := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, hρ]; push_cast; ring
  rw [Complex.ofReal_add, ← quad_re]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simp [G2, Fin.sum_univ_three]
  linear_combination (3 * (p:ℂ) / (ρ:ℂ) ^ 2 * ((starRingEnd ℂ) (v 0) * v 0 + (starRingEnd ℂ) (v 1) * v 1)) * hρc

lemma G11_quad (p q ρ₁ ρ₂ : ℝ) (z₁ z₂ w : ℂ) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * G11 p q ρ₁ ρ₂ z₁ z₂ w i j * v j) =
      (((2 * p / ρ₁ ^ 2) * Complex.normSq (v 0) + (2 * p / ρ₂ ^ 2) * Complex.normSq (v 1) +
      q * Complex.normSq (∑ i : Fin 3, star ((![2 * star z₁ / (ρ₁:ℂ), 2 * star z₂ / (ρ₂:ℂ), w⁻¹] : Fin 3 → ℂ) i) * v i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_add, ← quad_re]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  simp [G11, Fin.sum_univ_three]
  ring

lemma tail_pos {w : ℂ} (hw : w ≠ 0) (x y : ℂ) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    0 < Complex.normSq (∑ i : Fin 3, star ((![x, y, w⁻¹] : Fin 3 → ℂ) i) * v i) := by
  have hv2 : v 2 ≠ 0 := by
    intro h2
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact h2
  have hsum : ∑ i : Fin 3, star ((![x, y, w⁻¹] : Fin 3 → ℂ) i) * v i = star w⁻¹ * v 2 := by
    simp [Fin.sum_univ_three, hv0, hv1]
  rw [hsum]
  exact Complex.normSq_pos.mpr (mul_ne_zero (star_ne_zero.mpr (inv_ne_zero hw)) hv2)

lemma pos_of_three {A B C D : ℝ} (v : Fin 3 → ℂ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (htail : v 0 = 0 → v 1 = 0 → 0 < D) (hD : 0 ≤ D) :
    0 < A * Complex.normSq (v 0) + B * Complex.normSq (v 1) + C * D := by
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  have := mul_nonneg hA.le h0
  have := mul_nonneg hB.le h1
  have := mul_nonneg hC.le hD
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · have := mul_pos hC (htail hv0 hv1); linarith
    · have := mul_pos hB (Complex.normSq_pos.mpr hv1); linarith
  · have := mul_pos hA (Complex.normSq_pos.mpr hv0); linarith

lemma cp2_part (a : ℝ) (z₁ z₂ w : ℂ) (ha : 0 < a) (hw : w ≠ 0) :
    (∀ i j : Fin 3, star (localCP2Metric a z₁ z₂ w i j) = localCP2Metric a z₁ z₂ w j i) ∧
      (localCP2Metric a z₁ z₂ w).det = 3 ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j).re) := by
  have hρ : 0 < 1 + Complex.normSq z₁ + Complex.normSq z₂ := by
    have := Complex.normSq_nonneg z₁
    have := Complex.normSq_nonneg z₂
    linarith
  rw [cp2_eq]
  refine ⟨G2_herm _ _ _ _ _ _, ?_, ?_⟩
  · exact G2_det _ _ _ _ _ _ hw rfl hρ.ne' (ode2 ha (pow_pos hρ 3) hw)
  · intro v hv
    rw [G2_quad _ _ _ _ _ _ _ rfl, Complex.ofReal_re]
    have hp := calabiF'_pos (m := 2) ha
      (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 * Complex.normSq w))
    have hq := calabiF''_pos (m := 2) ha
      (Real.log ((1 + Complex.normSq z₁ + Complex.normSq z₂) ^ 3 * Complex.normSq w))
    have hk := div_pos (mul_pos (by norm_num : (0:ℝ) < 3) hp) (pow_pos hρ 2)
    have h3 := pos_of_three v hk hk hq
      (tail_pos hw (3 * star z₁ / (((1 + Complex.normSq z₁ + Complex.normSq z₂ : ℝ)) : ℂ))
        (3 * star z₂ / (((1 + Complex.normSq z₁ + Complex.normSq z₂ : ℝ)) : ℂ)) v hv)
      (Complex.normSq_nonneg _)
    have hE := mul_nonneg hk.le (Complex.normSq_nonneg (v 0 * star z₂ - v 1 * star z₁))
    nlinarith

lemma cp11_part (a : ℝ) (z₁ z₂ w : ℂ) (ha : 0 < a) (hw : w ≠ 0) :
    (∀ i j : Fin 3, star (localCP1CP1Metric a z₁ z₂ w i j) = localCP1CP1Metric a z₁ z₂ w j i) ∧
      (localCP1CP1Metric a z₁ z₂ w).det = (4 / 3 : ℂ) ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3,
          star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j).re) := by
  have hρ₁ : 0 < 1 + Complex.normSq z₁ := by
    have := Complex.normSq_nonneg z₁
    linarith
  have hρ₂ : 0 < 1 + Complex.normSq z₂ := by
    have := Complex.normSq_nonneg z₂
    linarith
  rw [cp11_eq]
  refine ⟨G11_herm _ _ _ _ _ _ _, ?_, ?_⟩
  · exact G11_det _ _ _ _ _ _ _ hw hρ₁.ne' hρ₂.ne'
      (ode2 ha (mul_pos (pow_pos hρ₁ 2) (pow_pos hρ₂ 2)) hw)
  · intro v hv
    rw [G11_quad, Complex.ofReal_re]
    have hp := calabiF'_pos (m := 2) ha
      (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 * Complex.normSq w))
    have hq := calabiF''_pos (m := 2) ha
      (Real.log ((1 + Complex.normSq z₁) ^ 2 * (1 + Complex.normSq z₂) ^ 2 * Complex.normSq w))
    exact pos_of_three v (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hp) (pow_pos hρ₁ 2))
      (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hp) (pow_pos hρ₂ 2)) hq (tail_pos hw _ _ v hv)
      (Complex.normSq_nonneg _)

end OMA.S_mo_212089.Helper

theorem OMA.solution : type_of% @OMA.S_mo_212089.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a _hm ha
    exact ⟨fun s => ⟨OMA.S_mo_212089.Helper.calabiF'_pos ha s,
             OMA.S_mo_212089.Helper.calabiF''_pos ha s⟩,
           fun s => OMA.S_mo_212089.Helper.calabiF'_hasDerivAt ha s,
           fun s => OMA.S_mo_212089.Helper.calabiF_ode ha s,
           fun M => OMA.S_mo_212089.Helper.calabiF''_sqrt_unbounded ha M⟩
  · intro a z₁ z₂ w ha hw
    exact OMA.S_mo_212089.Helper.cp2_part a z₁ z₂ w ha hw
  · intro a z₁ z₂ w ha hw
    exact OMA.S_mo_212089.Helper.cp11_part a z₁ z₂ w ha hw
