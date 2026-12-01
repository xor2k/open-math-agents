import OMAStatements.S_mo_86476

open Finset Filter

namespace OMA.S_mo_86476

private theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, Complex.exp_add, mul_add]

private theorem e_sub_int (x : ℝ) (k : ℤ) : e (x - k) = e x := by
  have hk : e (k : ℝ) = 1 := by
    rw [e, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  calc
    e (x - k) = e (x - k) * e (k : ℝ) := by rw [hk, mul_one]
    _ = e ((x - k) + k) := (e_add _ _).symm
    _ = e x := by rw [sub_add_cancel]

private theorem sin_pi_mul_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have lower {t : ℝ} (ht : δ ≤ t) (ht' : t ≤ 1 / 2) :
      2 * δ ≤ Real.sin (Real.pi * t) := by
    calc
      2 * δ ≤ 2 * t := by linarith
      _ = 2 / Real.pi * (Real.pi * t) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hδ.le.trans ht))
        (by nlinarith [Real.pi_pos])
  by_cases h : x ≤ 1 / 2
  · exact lower hx h
  · have hs : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
    simpa only [hs, Real.sin_pi_sub] using lower (t := 1 - x) (by linarith) (by linarith)

private noncomputable def coefficient (x : ℝ) : ℂ := (1 - e x)⁻¹

private theorem norm_sub_e_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : x ≤ 1 - δ) :
    4 * δ ≤ ‖1 - e x‖ := by
  have hs := sin_pi_mul_ge hδ hx hy
  have he : e x = Complex.exp (Complex.I * ↑(2 * Real.pi * x)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * x) / 2 = Real.pi * x by ring, Real.norm_of_nonneg (by linarith)]
  linarith

private theorem coefficient_eq {x : ℝ} (hx : 1 - e x ≠ 0) :
    coefficient x = ((1 / 2 : ℝ) : ℂ) + ((Real.cot (Real.pi * x) / 2 : ℝ) : ℂ) *
      Complex.I := by
  have hc : (Real.cot (Real.pi * x) : ℂ) = (e x + 1) / (Complex.I * (1 - e x)) := by
    rw [Complex.ofReal_cot, Complex.ofReal_mul, Complex.cot_pi_eq_exp_ratio]
    rfl
  simp only [Complex.ofReal_div]
  rw [hc, coefficient]
  push_cast
  field_simp [hx, Complex.I_ne_zero]
  ring

private theorem cot_pi_mul_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    Real.cot (Real.pi * y) ≤ Real.cot (Real.pi * x) := by
  have hs (t : ℝ) (ht : 0 < t) (ht' : t < 1) : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_le_div_iff₀ (hs y (hx.trans_le hxy) hy) (hs x hx (hxy.trans_lt hy))]
  have hh : 0 ≤ Real.sin (Real.pi * y - Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hx.le,
        mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy.le)])
  rw [Real.sin_sub] at hh
  linarith

private theorem sum_Ico_sub_next {A : Type*} [AddCommGroup A] (g : ℕ → A) {a b : ℕ}
    (hab : a ≤ b) : ∑ n ∈ Ico a b, (g n - g (n + 1)) = g a - g b := by
  simpa only [neg_sub_neg] using sum_Ico_sub (fun n => -g n) hab

private theorem norm_sum_mul_sub_le (p z : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b)
    (hz : ∀ n, ‖z n‖ = 1) :
    ‖∑ n ∈ Icc a b, p n * (z n - z (n + 1))‖ ≤
      ‖p a‖ + ‖p b‖ + ∑ n ∈ Ico a b, ‖p (n + 1) - p n‖ := by
  have hsplit :
      (∑ n ∈ Ico a b, p n * (z n - z (n + 1))) =
        ∑ n ∈ Ico a b, ((p n * z n - p (n + 1) * z (n + 1)) +
          (p (n + 1) - p n) * z (n + 1)) :=
    sum_congr rfl fun n _ => by ring
  have hsum : (∑ n ∈ Icc a b, p n * (z n - z (n + 1))) =
      (p a * z a - p b * z (b + 1)) +
        ∑ n ∈ Ico a b, (p (n + 1) - p n) * z (n + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hab, hsplit, sum_add_distrib,
      sum_Ico_sub_next (fun n => p n * z n) hab]
    ring
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul, hz, mul_one] using norm_sub_le (p a * z a) (p b * z (b + 1))
  · simpa only [norm_mul, hz, mul_one] using
      norm_sum_le (Ico a b) (fun n => (p (n + 1) - p n) * z (n + 1))

/-- The weighted first-difference estimate on an interval between successive integers. -/
private theorem norm_sum_of_good_increments (f w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {R : ℝ} (hR : 0 < R) (k : ℤ)
    (hinc : MonotoneOn (fun n => f (n + 1) - f n) (Set.Icc a b))
    (hband : ∀ n ∈ Icc a b, 1 / (4 * R) ≤ f (n + 1) - f n - k ∧
      f (n + 1) - f n - k ≤ 1 - 1 / (4 * R))
    (hw : ∀ n ∈ Icc a b, 0 ≤ w n ∧ w n ≤ 1 / R)
    (hwanti : AntitoneOn w (Set.Icc a b)) :
    ‖∑ n ∈ Icc a b, (w n : ℂ) * e (f n)‖ ≤ 5 := by
  let t (n : ℕ) := f (n + 1) - f n - (k : ℝ)
  let c (n : ℕ) := coefficient (t n)
  let q (n : ℕ) := (c n).im
  let p (n : ℕ) := (w n : ℂ) * c n
  let z (n : ℕ) := e (f n)
  have hlo (n : ℕ) (hn : n ∈ Icc a b) : 1 / R ≤ ‖1 - e (t n)‖ := by
    have h := norm_sub_e_ge (by positivity) (hband n hn).1 (hband n hn).2
    convert h using 1
    field_simp
  have hne (n : ℕ) (hn : n ∈ Icc a b) : 1 - e (t n) ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 1 / R).trans_le (hlo n hn))
  have hc (n : ℕ) (hn : n ∈ Icc a b) : ‖c n‖ ≤ R := by
    change ‖(1 - e (t n))⁻¹‖ ≤ R
    rw [norm_inv, ← one_div]
    simpa [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 1 / R) (hlo n hn)
  have hproj (n : ℕ) (hn : n ∈ Icc a b) :
      (c n).re = 1 / 2 ∧ q n = Real.cot (Real.pi * t n) / 2 := by
    simp only [q, c, coefficient_eq (hne n hn), Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, and_self]
  have hterm (n : ℕ) (hn : n ∈ Icc a b) :
      (w n : ℂ) * e (f n) = p n * (z n - z (n + 1)) := by
    have he : e (t n) * z n = z (n + 1) := by
      dsimp [t, z]
      rw [e_sub_int, ← e_add, sub_add_cancel]
    rw [← he, show z n - e (t n) * z n = (1 - e (t n)) * z n by ring]
    change (w n : ℂ) * z n = ((w n : ℂ) * c n) * ((1 - e (t n)) * z n)
    simp only [mul_assoc, c, coefficient, ← mul_assoc ((1 - e (t n))⁻¹), inv_mul_cancel₀ (hne n hn),
      one_mul]
  have hp (n : ℕ) (hn : n ∈ Icc a b) : ‖p n‖ ≤ 1 := by
    dsimp only [p]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n hn).1]
    calc
      w n * ‖c n‖ ≤ (1 / R) * R :=
        mul_le_mul (hw n hn).2 (hc n hn) (norm_nonneg _) (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hR)
  have hchange (n : ℕ) (hn : n ∈ Ico a b) :
      ‖p (n + 1) - p n‖ ≤ (1 / R) * (q n - q (n + 1)) + (w n - w (n + 1)) * R := by
    have hm := mem_Ico.mp hn
    have hn₀ : n ∈ Icc a b := mem_Icc.mpr ⟨hm.1, hm.2.le⟩
    have hn₁ : n + 1 ∈ Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
    have hq : q (n + 1) ≤ q n := by
      rw [(hproj _ hn₀).2, (hproj _ hn₁).2]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine cot_pi_mul_anti ((by positivity : 0 < 1 / (4 * R)).trans_le (hband _ hn₀).1)
        (sub_le_sub_right (hinc (mem_Icc.mp hn₀) (mem_Icc.mp hn₁) (by omega)) _) ?_
      have h := (hband _ hn₁).2
      change t (n + 1) ≤ 1 - 1 / (4 * R) at h
      linarith [show 0 < 1 / (4 * R) by positivity]
    have hd : ‖c (n + 1) - c n‖ = q n - q (n + 1) := by
      have heq : c (n + 1) - c n = ((q n - q (n + 1) : ℝ) : ℂ) * (-Complex.I) := by
        apply Complex.ext
        · simp [Complex.sub_re, (hproj _ hn₀).1, (hproj _ hn₁).1, Complex.mul_re]
        · simp [q, Complex.sub_im, Complex.mul_im]
      rw [heq, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hq)]
    have hwd := hwanti (mem_Icc.mp hn₀) (mem_Icc.mp hn₁) (by omega)
    have heq : p (n + 1) - p n =
        (w (n + 1) : ℂ) * (c (n + 1) - c n) - ((w n - w (n + 1) : ℝ) : ℂ) * c n := by
      dsimp [p]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ ‖(w (n + 1) : ℂ) * (c (n + 1) - c n)‖ + ‖((w n - w (n + 1) : ℝ) : ℂ) * c n‖ :=
        norm_sub_le _ _
      _ = w (n + 1) * (q n - q (n + 1)) + (w n - w (n + 1)) * ‖c n‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hw _ hn₁).1, Real.norm_of_nonneg (sub_nonneg.mpr hwd), hd]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hw _ hn₁).2 (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (hc _ hn₀) (sub_nonneg.mpr hwd))
  have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
  have hq : q a - q b ≤ 2 * R := by
    have hqa := abs_le.mp ((Complex.abs_im_le_norm (c a)).trans (hc _ ha))
    have hqb := abs_le.mp ((Complex.abs_im_le_norm (c b)).trans (hc _ hb))
    change -R ≤ q a ∧ q a ≤ R at hqa
    change -R ≤ q b ∧ q b ≤ R at hqb
    linarith [hqa.2, hqb.1]
  have hv : (∑ n ∈ Ico a b, ‖p (n + 1) - p n‖) ≤ 3 := calc
    _ ≤ ∑ n ∈ Ico a b, ((1 / R) * (q n - q (n + 1)) + (w n - w (n + 1)) * R) :=
      sum_le_sum hchange
    _ = (1 / R) * (q a - q b) + (w a - w b) * R := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_Ico_sub_next q hab, sum_Ico_sub_next w hab]
    _ ≤ (1 / R) * (2 * R) + (1 / R) * R :=
      add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith [(hw _ ha).2, (hw _ hb).1]) hR.le)
    _ = 3 := by field_simp; ring
  rw [sum_congr rfl hterm]
  exact (norm_sum_mul_sub_le p z hab (fun n => norm_e (f n))).trans
    (by linarith [hp _ ha, hp _ hb])

private noncomputable def phase (α β x : ℝ) : ℝ := α * x + β * x * Real.log x

private noncomputable def increment (α β x : ℝ) : ℝ := phase α β (x + 1) - phase α β x

private theorem hasDerivAt_phase (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase α β) (α + β * (1 + Real.log x)) x := by
  have linear (c : ℝ) : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h := (linear α).add ((linear β).mul (Real.hasDerivAt_log hx.ne'))
  have heq : α + (β * Real.log x + β * x * x⁻¹) = α + β * (1 + Real.log x) := by
    field_simp
    ring
  rw [heq] at h
  exact h

private theorem hasDerivAt_increment (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (increment α β) (β * (Real.log (x + 1) - Real.log x)) x := by
  have shift : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h := ((hasDerivAt_phase α β (show 0 < x + 1 by positivity)).comp x shift).sub
    (hasDerivAt_phase α β hx)
  have heq : (α + β * (1 + Real.log (x + 1))) * 1 - (α + β * (1 + Real.log x)) =
      β * (Real.log (x + 1) - Real.log x) := by ring
  rw [heq] at h
  exact h

/-- The phase increment varies at a rate comparable to `β / M` on a dyadic interval. -/
private theorem increment_bounds (α : ℝ) {β M x y : ℝ} (hβ : 0 < β) (hM : 1 ≤ M)
    (hMx : M ≤ x) (hxy : x ≤ y) (hyM : y ≤ 2 * M) :
    (β / (3 * M)) * (y - x) ≤ increment α β y - increment α β x ∧
      increment α β y - increment α β x ≤ (β / M) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have xpos (c : ℝ) (hc : x ≤ c) : 0 < c := by linarith
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope (increment α β) hxy
    (fun z hz => (hasDerivAt_increment α β (xpos z hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => (hasDerivAt_increment α β
      (xpos z hz.1.le)).differentiableAt.differentiableWithinAt)
  have hcp : 0 < c := xpos c hc.1.le
  have hc1 : 0 < c + 1 := by positivity
  rw [(hasDerivAt_increment α β hcp).deriv] at h
  have heq := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp h
  have hlog := Real.log_div hc1.ne' hcp.ne'
  have hl : 1 / (3 * M) ≤ Real.log (c + 1) - Real.log c := calc
    _ ≤ 1 / (c + 1) := one_div_le_one_div_of_le hc1 (by linarith [hc.2])
    _ = 1 - ((c + 1) / c)⁻¹ := by field_simp; ring
    _ ≤ Real.log ((c + 1) / c) := Real.one_sub_inv_le_log_of_pos (by positivity)
    _ = _ := hlog
  have hu : Real.log (c + 1) - Real.log c ≤ 1 / M := calc
    _ = Real.log ((c + 1) / c) := hlog.symm
    _ ≤ (c + 1) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 1 / c := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (hMx.trans hc.1.le)
  rw [← heq]
  constructor
  · simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hβ.le) (sub_nonneg.mpr hxy.le)
  · simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hβ.le) (sub_nonneg.mpr hxy.le)

private noncomputable def weight (n : ℕ) : ℝ := 1 / Real.sqrt (n : ℝ)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private theorem weight_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : weight b ≤ weight a :=
  one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast ha))
    (Real.sqrt_le_sqrt (by exact_mod_cast hab))

private theorem one_le_sqrt_nat {M : ℕ} (hM : 1 ≤ M) : 1 ≤ Real.sqrt (M : ℝ) := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hM : (1 : ℝ) ≤ M)

private theorem norm_sum_of_short_interval (f : ℕ → ℝ) {M a b : ℕ}
    (hM : 1 ≤ M) (hMa : M ≤ a) (hab : a ≤ b) {β : ℝ} (hβ : 0 < β)
    (hlen : (β / (3 * (M : ℝ))) * ((b : ℝ) - a) ≤ 2 / (4 * Real.sqrt (M : ℝ))) :
    ‖∑ n ∈ Icc a b, (weight n : ℂ) * e (f n)‖ ≤ 1 + 2 / β := by
  let R := Real.sqrt (M : ℝ)
  have hR1 : 1 ≤ R := one_le_sqrt_nat hM
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hdiv : ((b : ℝ) - a) / R ≤ 2 / β := by
    have hs := (div_le_div_iff₀ (show 0 < 3 * (M : ℝ) by positivity)
      (show 0 < 4 * R by positivity)).mp (by rwa [div_mul_eq_mul_div] at hlen)
    have hMR : R * R = (M : ℝ) := Real.mul_self_sqrt hMp.le
    rw [← hMR] at hs
    apply (div_le_div_iff₀ hR hβ).mpr
    by_contra! hn
    nlinarith only [hs, mul_lt_mul_of_pos_right hn hR, sq_nonneg R]
  calc
    _ ≤ ∑ n ∈ Icc a b, ‖(weight n : ℂ) * e (f n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc a b, 1 / R := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg n)]
      exact weight_anti hM (hMa.trans (mem_Icc.mp hn).1)
    _ = (((b : ℝ) - a) + 1) / R := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (show a ≤ b + 1 by omega)]
      push_cast
      ring
    _ ≤ _ := by
      rw [add_div]
      have h : 1 / R ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hR1).trans_eq (by norm_num)
      linarith only [hdiv, h]

private theorem exists_Icc_eq_of_between {s : Finset ℕ} (hne : s.Nonempty)
    (h : ∀ ⦃i j k⦄, i ∈ s → k ∈ s → i ≤ j → j ≤ k → j ∈ s) :
    ∃ a b, a ≤ b ∧ s = Icc a b := by
  let a := s.min' hne
  let b := s.max' hne
  have ha : a ∈ s := min'_mem s hne
  have hb : b ∈ s := max'_mem s hne
  refine ⟨a, b, min'_le s b hb, ?_⟩
  ext n
  exact ⟨fun hn => mem_Icc.mpr ⟨min'_le s n hn, le_max' s n hn⟩,
    fun hn => h ha hb (mem_Icc.mp hn).1 (mem_Icc.mp hn).2⟩

/-- On each dyadic block there are only boundedly many integer strips of phase increments. -/
private theorem norm_sum_dyadic_le (α : ℝ) {β : ℝ} (hβ : 0 < β) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hN : N ≤ 2 * M) :
    ‖∑ n ∈ Icc M N, (weight n : ℂ) * e (phase α β n)‖ ≤ (β + 2) * (6 + 2 / β) := by
  classical
  let R := Real.sqrt (M : ℝ)
  let δ := 1 / (4 * R)
  let f (n : ℕ) := phase α β n
  let d (n : ℕ) := increment α β n
  let g (n : ℕ) := (weight n : ℂ) * e (f n)
  have hR : 0 < R := zero_lt_one.trans_le (one_le_sqrt_nat hM)
  have hf (n : ℕ) : f (n + 1) - f n = d n := by simp only [f, d, increment, Nat.cast_add, Nat.cast_one]
  have hslope {i j : ℕ} (hi : M ≤ i) (hj : j ≤ N) (hij : i ≤ j) :
      (β / (3 * (M : ℝ))) * ((j : ℝ) - i) ≤ d j - d i ∧
        d j - d i ≤ (β / (M : ℝ)) * ((j : ℝ) - i) :=
    increment_bounds α hβ (by exact_mod_cast hM) (by exact_mod_cast hi) (by exact_mod_cast hij)
      (by exact_mod_cast hj.trans hN)
  have hmono : MonotoneOn d (Set.Icc M N) := by
    intro i hi j hj hij
    have hdiff : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    exact sub_nonneg.mp ((mul_nonneg (by positivity) hdiff).trans (hslope hi.1 hj.2 hij).1)
  let label (n : ℕ) : ℤ := ⌊d n + δ⌋
  let keys := Icc (label M) (label N)
  have hlabel : MonotoneOn label (Set.Icc M N) := by
    intro i hi j hj hij
    exact Int.floor_mono (add_le_add (hmono hi hj hij) le_rfl)
  have hmaps (n : ℕ) (hn : n ∈ Icc M N) : label n ∈ keys := by
    have hm := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hlabel ⟨le_rfl, hMN⟩ hm hm.1, hlabel hm ⟨hMN, le_rfl⟩ hm.2⟩
  have hspan : d N - d M ≤ β := calc
    _ ≤ (β / (M : ℝ)) * ((N : ℝ) - M) := (hslope le_rfl le_rfl hMN).2
    _ ≤ (β / (M : ℝ)) * (M : ℝ) := by
      have h : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)
  have hcount : (keys.card : ℝ) ≤ β + 2 := by
    have hle : label M ≤ label N := hlabel ⟨le_rfl, hMN⟩ ⟨hMN, le_rfl⟩ hMN
    have hki : (keys.card : ℤ) = label N + 1 - label M := by
      change ((Icc (label M) (label N)).card : ℤ) = _
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hkr : (keys.card : ℝ) = (label N : ℝ) + 1 - (label M : ℝ) := by exact_mod_cast hki
    have hlo : d M + δ < (label M : ℝ) + 1 := Int.lt_floor_add_one _
    have hhi : (label N : ℝ) ≤ d N + δ := Int.floor_le _
    linarith only [hkr, hlo, hhi, hspan]
  have hstrip (n : ℕ) (k : ℤ) (hk : label n = k) :
      (k : ℝ) - δ ≤ d n ∧ d n < (k : ℝ) + 1 - δ := by
    have hlo : (label n : ℝ) ≤ d n + δ := Int.floor_le _
    have hhi : d n + δ < (label n : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hk] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  let whole (k : ℤ) := (Icc M N).filter (fun n => label n = k)
  let inPiece (k : ℤ) (near : Bool) (n : ℕ) : Prop :=
    match near with
    | true => d n ≤ (k : ℝ) + δ
    | false => (k : ℝ) + δ < d n
  let piece (k : ℤ) (near : Bool) := (whole k).filter (inPiece k near)
  have hpiece (k : ℤ) (near : Bool) :
      ‖∑ n ∈ piece k near, g n‖ ≤ if near then 1 + 2 / β else 5 := by
    by_cases hne : (piece k near).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      cases near
      · norm_num
      · change 0 ≤ 1 + 2 / β
        positivity
    have hbetween ⦃i j l : ℕ⦄ (hi : i ∈ piece k near) (hl : l ∈ piece k near)
        (hij : i ≤ j) (hjl : j ≤ l) : j ∈ piece k near := by
      simp only [piece, whole, mem_filter] at hi hl ⊢
      have hiM := mem_Icc.mp hi.1.1
      have hlM := mem_Icc.mp hl.1.1
      have hjM : j ∈ Set.Icc M N := ⟨hiM.1.trans hij, hjl.trans hlM.2⟩
      have heq : label j = k := by
        apply le_antisymm
        · exact (hlabel hjM hlM hjl).trans_eq hl.1.2
        · exact hi.1.2 ▸ hlabel hiM hjM hij
      refine ⟨⟨mem_Icc.mpr hjM, heq⟩, ?_⟩
      cases near
      · exact lt_of_lt_of_le hi.2 (hmono hiM hjM hij)
      · exact (hmono hjM hlM hjl).trans hl.2
    obtain ⟨a, b, hab, hs⟩ := exists_Icc_eq_of_between hne hbetween
    have data (n : ℕ) (hn : n ∈ Icc a b) :
        n ∈ Icc M N ∧ label n = k ∧ inPiece k near n := by
      have h : n ∈ piece k near := hs.symm ▸ hn
      simpa only [piece, whole, mem_filter, and_assoc] using h
    rw [hs]
    cases near
    · apply norm_sum_of_good_increments f weight hab hR k
      · intro i hi j hj hij
        change f (i + 1) - f i ≤ f (j + 1) - f j
        rw [hf i, hf j]
        exact hmono (mem_Icc.mp (data i (mem_Icc.mpr hi)).1)
          (mem_Icc.mp (data j (mem_Icc.mpr hj)).1) hij
      · intro n hn
        rw [hf]
        have h := data n hn
        have hlo : (k : ℝ) + δ < d n := h.2.2
        have hhi := (hstrip n k h.2.1).2
        change δ ≤ d n - (k : ℝ) ∧ d n - (k : ℝ) ≤ 1 - δ
        exact ⟨by linarith, by linarith⟩
      · intro n hn
        exact ⟨weight_nonneg n, weight_anti hM (mem_Icc.mp (data n hn).1).1⟩
      · intro i hi j _ hij
        exact weight_anti (hM.trans (mem_Icc.mp (data i (mem_Icc.mpr hi)).1).1) hij
    · have ha := data a (mem_Icc.mpr ⟨le_rfl, hab⟩)
      have hb := data b (mem_Icc.mpr ⟨hab, le_rfl⟩)
      have hlo := (hstrip a k ha.2.1).1
      have hhi : d b ≤ (k : ℝ) + δ := hb.2.2
      have hMa := (mem_Icc.mp ha.1).1
      have hlen : (β / (3 * (M : ℝ))) * ((b : ℝ) - a) ≤ 2 * δ :=
        (hslope hMa (mem_Icc.mp hb.1).2 hab).1.trans (by linarith)
      exact norm_sum_of_short_interval f hM hMa hab hβ
        (by simpa only [δ, R, div_eq_mul_inv, one_mul] using hlen)
  change ‖∑ n ∈ Icc M N, g n‖ ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps g]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ keys, (6 + 2 / β) := by
      apply sum_le_sum
      intro k _
      change ‖∑ n ∈ whole k, g n‖ ≤ _
      have hsplit : (∑ n ∈ piece k true, g n) + (∑ n ∈ piece k false, g n) = ∑ n ∈ whole k, g n := by
        simpa only [piece, inPiece, not_le] using
          sum_filter_add_sum_filter_not (whole k) (fun n => d n ≤ (k : ℝ) + δ) g
      rw [← hsplit]
      have h := add_le_add (hpiece k true) (hpiece k false)
      change _ ≤ (1 + 2 / β) + 5 at h
      exact (norm_add_le _ _).trans (h.trans_eq (by ring))
    _ = (keys.card : ℝ) * (6 + 2 / β) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

private theorem isBigO_of_pos_beta (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Asymptotics.IsBigO atTop (S α β) (fun N : ℕ => Real.log N) := by
  let C := (β + 2) * (6 + 2 / β)
  have hC : 1 ≤ C := calc
    (1 : ℝ) ≤ 2 * 6 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith [show 0 ≤ 2 / β by positivity])
      (by norm_num) (by positivity)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum (N : ℕ) (hN : 1 ≤ N) : ‖S α β N‖ ≤ C * (1 + Real.log N / Real.log 2) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hN1 : N = 1
      · subst N
        simpa [S, norm_mul, norm_e] using hC
      let m := N / 2
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmN : m < N := by dsimp [m]; omega
      have h₂m : 2 * m ≤ N := by dsimp [m]; omega
      have hblock : N ≤ 2 * (m + 1) := by dsimp [m]; omega
      have hsplit : S α β N = S α β m +
          ∑ n ∈ Icc (m + 1) N, (weight n : ℂ) * e (phase α β n) := by
        simp only [S, weight, phase, ← Ico_add_one_right_eq_Icc]
        exact (sum_Ico_consecutive _ (by omega) (by omega)).symm
      have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
      have hlog : Real.log 2 + Real.log (m : ℝ) ≤ Real.log N := calc
        _ = Real.log (2 * (m : ℝ)) := (Real.log_mul (by norm_num) hmr.ne').symm
        _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast h₂m)
      have hscale : (1 + Real.log (m : ℝ) / Real.log 2) + 1 ≤ 1 + Real.log N / Real.log 2 := by
        have h := div_le_div_of_nonneg_right hlog hL.le
        rw [add_div, div_self hL.ne'] at h
        linarith only [h]
      rw [hsplit]
      calc
        _ ≤ ‖S α β m‖ + ‖∑ n ∈ Icc (m + 1) N, (weight n : ℂ) * e (phase α β n)‖ :=
          norm_add_le _ _
        _ ≤ C * (1 + Real.log (m : ℝ) / Real.log 2) + C :=
          add_le_add (ih m hmN hm) (norm_sum_dyadic_le α hβ (by omega) (by omega) hblock)
        _ = C * ((1 + Real.log (m : ℝ) / Real.log 2) + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale (zero_le_one.trans hC)
  refine Asymptotics.IsBigO.of_bound (2 * C / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hscale : 1 ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hL).2 (by simpa using hlog)
  rw [Real.norm_of_nonneg (hL.le.trans hlog)]
  calc
    _ ≤ C * (1 + Real.log (N : ℝ) / Real.log 2) := hsum N (by omega)
    _ ≤ C * (2 * (Real.log (N : ℝ) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hscale]) (zero_le_one.trans hC)
    _ = _ := by ring

private theorem e_neg_eq_conj (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, htwo]

private theorem S_neg (α β : ℝ) (N : ℕ) : S (-α) (-β) N = (starRingEnd ℂ) (S α β N) := by
  simp only [S, map_sum, map_mul, Complex.conj_ofReal]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [← e_neg_eq_conj]
  congr 1
  ring

end OMA.S_mo_86476

open OMA.S_mo_86476 in
theorem OMA.solution : type_of% @OMA.S_mo_86476.main := by
  intro α β _ hβ
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_of_pos_beta (-α) (neg_pos.mpr hneg))
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with N hN
    rwa [S_neg, Complex.norm_conj] at hN
  · exact isBigO_of_pos_beta α hpos
