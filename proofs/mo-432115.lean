import OMAStatements.S_mo_432115

open OMA.S_mo_432115

namespace OMA.P432115

open MeasureTheory

section algebra

/-- The real part of the summand. -/
noncomputable def g (a b c : ℂ) : ℝ :=
  ((b - a).re * (c - a).re + (b - a).im * (c - a).im) / (Complex.normSq (b - a) * Complex.normSq (c - a))

theorem alg (a b c d : ℝ) (hP : a * a + b * b ≠ 0) (hQ : c * c + d * d ≠ 0)
    (hR : (a - c) * (a - c) + (b - d) * (b - d) ≠ 0) :
    4 * (b * c - a * d) ^ 2 / ((a * a + b * b) * (c * c + d * d) * ((a - c) * (a - c) + (b - d) * (b - d))) =
      2 * ((a * c + b * d) / ((a * a + b * b) * (c * c + d * d)) +
        (-a * (c - a) + -b * (d - b)) / ((a * a + b * b) * ((a - c) * (a - c) + (b - d) * (b - d))) +
        (-c * (a - c) + -d * (b - d)) / ((c * c + d * d) * ((a - c) * (a - c) + (b - d) * (b - d)))) := by
  have h (P Q R x y z : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) :
      2 * (x / (P * Q) + y / (P * R) + z / (Q * R)) = 2 * (x * R + y * Q + z * P) / (P * Q * R) := by
    field_simp
  rw [h _ _ _ _ _ _ hP hQ hR]
  congr 1
  ring

theorem menger_sq (z w u : ℂ) (h1 : z ≠ w) (h2 : z ≠ u) (h3 : w ≠ u) :
    menger z w u ^ 2 = 2 * (g z w u + g w z u + g u z w) := by
  have hP : (w - z).re * (w - z).re + (w - z).im * (w - z).im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 (sub_ne_zero.2 h1.symm)).ne'
  have hQ : (u - z).re * (u - z).re + (u - z).im * (u - z).im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 (sub_ne_zero.2 h2.symm)).ne'
  have hR : ((w - z).re - (u - z).re) * ((w - z).re - (u - z).re) +
      ((w - z).im - (u - z).im) * ((w - z).im - (u - z).im) ≠ 0 := by
    have h4 := (Complex.normSq_pos.2 (sub_ne_zero.2 h3)).ne'
    rw [Complex.normSq_apply] at h4
    simp only [Complex.sub_re, Complex.sub_im] at h4 ⊢
    convert h4 using 2 <;> ring
  have key := alg _ _ _ _ hP hQ hR
  have e1 : menger z w u ^ 2 = 4 * ((w - z).im * (u - z).re - (w - z).re * (u - z).im) ^ 2 /
      (((w - z).re * (w - z).re + (w - z).im * (w - z).im) * ((u - z).re * (u - z).re + (u - z).im * (u - z).im) *
        (((w - z).re - (u - z).re) * ((w - z).re - (u - z).re) +
          ((w - z).im - (u - z).im) * ((w - z).im - (u - z).im))) := by
    rw [menger, div_pow, mul_pow, mul_pow, mul_pow, sq_abs, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    congr 1 <;> ring
  rw [e1, key]
  simp only [g, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  congr 2
  · congr 1
    congr 1 <;> ring
  · congr 1 <;> ring

theorem term_add (a b c : ℂ) : term a b c + term a c b = ((2 * g a b c : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [term, g, Complex.add_re, Complex.inv_re, Complex.normSq_mul, Complex.normSq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    ring
  · simp only [term, g, Complex.add_im, Complex.inv_im, Complex.normSq_mul, Complex.normSq_conj, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

theorem melnikov (z w u : ℂ) (h1 : z ≠ w) (h2 : z ≠ u) (h3 : w ≠ u) :
    term z w u + term z u w + term w z u + term w u z + term u z w + term u w z = ((menger z w u ^ 2 : ℝ) : ℂ) := by
  have h4 : term z w u + term z u w + term w z u + term w u z + term u z w + term u w z =
      (term z w u + term z u w) + (term w z u + term w u z) + (term u z w + term u w z) := by ring
  rw [h4, term_add, term_add, term_add, menger_sq z w u h1 h2 h3]
  push_cast
  ring

end algebra

section kernel

/-- The truncated kernel. -/
noncomputable def k (ε : ℝ) (z w : ℂ) : ℂ := if ε < ‖w - z‖ then (w - z)⁻¹ else 0

noncomputable def F (ε : ℝ) (z w u : ℂ) : ℝ := (k ε z w).re * (k ε z u).re + (k ε z w).im * (k ε z u).im

noncomputable def G (ε : ℝ) (z w u : ℂ) : ℝ := if ε < ‖w - u‖ then F ε z w u else 0

noncomputable def E (ε : ℝ) (z w u : ℂ) : ℝ := if ε < ‖w - u‖ then 0 else F ε z w u

theorem F_eq (ε : ℝ) (z w u : ℂ) : F ε z w u = G ε z w u + E ε z w u := by
  unfold G E
  split_ifs <;> simp

variable {ε : ℝ} (hε : 0 < ε)

theorem k_meas : Measurable fun p : ℂ × ℂ => k ε p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem F_meas : Measurable fun p : ℂ × ℂ × ℂ => F ε p.1 p.2.1 p.2.2 := by
  have h1 : Measurable fun p : ℂ × ℂ × ℂ => k ε p.1 p.2.1 :=
    k_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : ℂ × ℂ × ℂ => k ε p.1 p.2.2 :=
    k_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact ((Complex.measurable_re.comp h1).mul (Complex.measurable_re.comp h2)).add
    ((Complex.measurable_im.comp h1).mul (Complex.measurable_im.comp h2))

theorem far_meas : MeasurableSet {p : ℂ × ℂ × ℂ | ε < ‖p.2.1 - p.2.2‖} :=
  measurableSet_lt measurable_const (by fun_prop)

theorem G_meas : Measurable fun p : ℂ × ℂ × ℂ => G ε p.1 p.2.1 p.2.2 :=
  Measurable.ite far_meas F_meas measurable_const

theorem E_meas : Measurable fun p : ℂ × ℂ × ℂ => E ε p.1 p.2.1 p.2.2 :=
  Measurable.ite far_meas measurable_const F_meas

include hε

theorem k_bound (z w : ℂ) : ‖k ε z w‖ ≤ ε⁻¹ := by
  unfold k
  split_ifs with h
  · rw [norm_inv]
    exact inv_anti₀ hε h.le
  · rw [norm_zero]
    exact (inv_pos.2 hε).le

omit hε in
theorem F_le (z w u : ℂ) : |F ε z w u| ≤ ‖k ε z w‖ * ‖k ε z u‖ := by
  have h : F ε z w u = (k ε z w * (starRingEnd ℂ) (k ε z u)).re := by
    simp only [F, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

theorem F_bound (z w u : ℂ) : |F ε z w u| ≤ ε⁻¹ * ε⁻¹ :=
  (F_le z w u).trans (mul_le_mul (k_bound hε z w) (k_bound hε z u) (norm_nonneg _) (inv_pos.2 hε).le)

theorem G_bound (z w u : ℂ) : |G ε z w u| ≤ ε⁻¹ * ε⁻¹ := by
  unfold G
  split_ifs
  · exact F_bound hε z w u
  · rw [abs_zero]
    exact mul_self_nonneg _

theorem E_bound (z w u : ℂ) : |E ε z w u| ≤ ε⁻¹ * ε⁻¹ := by
  unfold E
  split_ifs
  · rw [abs_zero]
    exact mul_self_nonneg _
  · exact F_bound hε z w u

theorem F_far (z w u : ℂ) (h1 : ε < ‖w - z‖) (h2 : ε < ‖u - z‖) : F ε z w u = g z w u := by
  have h3 : Complex.normSq (w - z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_pos (hε.trans h1) 2).ne'
  have h4 : Complex.normSq (u - z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_pos (hε.trans h2) 2).ne'
  simp only [F, k, if_pos h1, if_pos h2, Complex.inv_re, Complex.inv_im, g]
  field_simp

omit hε in
theorem F_zero_left (z w u : ℂ) (h : ¬ ε < ‖w - z‖) : F ε z w u = 0 := by
  simp [F, k, if_neg h]

omit hε in
theorem F_zero_right (z w u : ℂ) (h : ¬ ε < ‖u - z‖) : F ε z w u = 0 := by
  simp [F, k, if_neg h]

theorem curv_eq (z w u : ℂ) :
    (if ε < ‖w - z‖ ∧ ε < ‖u - z‖ ∧ ε < ‖w - u‖ then menger z w u ^ 2 else 0) =
      2 * (G ε z w u + G ε w z u + G ε u z w) := by
  have r1 := norm_sub_rev z w
  have r2 := norm_sub_rev z u
  have r3 := norm_sub_rev u w
  by_cases h1 : ε < ‖w - z‖
  · by_cases h2 : ε < ‖u - z‖
    · by_cases h3 : ε < ‖w - u‖
      · have n1 : z ≠ w := by rintro rfl; simp at h1; linarith
        have n2 : z ≠ u := by rintro rfl; simp at h2; linarith
        have n3 : w ≠ u := by rintro rfl; simp at h3; linarith
        rw [if_pos ⟨h1, h2, h3⟩, menger_sq z w u n1 n2 n3, G, G, G, if_pos h3, if_pos (by rwa [r2]),
          if_pos (by rwa [r1]), F_far hε z w u h1 h2, F_far hε w z u (by rwa [r1]) (by rwa [r3]),
          F_far hε u z w (by rwa [r2]) h3]
      · rw [if_neg (by tauto), G, G, G, if_neg h3, F_zero_right w z u (by rwa [r3]), F_zero_right u z w h3]
        simp
    · rw [if_neg (by tauto), G, G, G, F_zero_right z w u h2, if_neg (show ¬ ε < ‖z - u‖ by rwa [r2]),
        F_zero_left u z w (by rwa [r2])]
      simp
  · rw [if_neg (by tauto), G, G, G, F_zero_left z w u h1, F_zero_left w z u (by rwa [r1]),
      if_neg (show ¬ ε < ‖z - w‖ by rwa [r1])]
    simp

/-- The majorant of the error term. -/
theorem E_le (z w u : ℂ) : |E ε z w u| ≤
    (Metric.closedBall w ε).indicator (fun _ => 2 * (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0)) u := by
  have hnn : 0 ≤ 2 * (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) := by
    split_ifs
    · positivity
    · simp
  by_cases h : ε < ‖w - u‖
  · rw [E, if_pos h, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => hnn) _
  rw [E, if_neg h]
  by_cases h1 : ε < ‖w - z‖
  · have hu : u ∈ Metric.closedBall w ε := by
      rw [mem_closedBall_iff_norm, norm_sub_rev]
      exact not_lt.1 h
    rw [Set.indicator_of_mem hu, if_pos h1]
    refine (F_le z w u).trans ?_
    have hw : 0 < ‖w - z‖ := hε.trans h1
    by_cases h2 : ε < ‖u - z‖
    · have hu' : 0 < ‖u - z‖ := hε.trans h2
      have h3 : ‖w - z‖ ≤ 2 * ‖u - z‖ := by
        have h4 : ‖w - z‖ ≤ ‖w - u‖ + ‖u - z‖ := by
          calc ‖w - z‖ = ‖(w - u) + (u - z)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        linarith [not_lt.1 h]
      simp only [k, if_pos h1, if_pos h2, norm_inv]
      have h5 : ‖u - z‖⁻¹ ≤ 2 * ‖w - z‖⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hw, inv_mul_le_iff₀ hu']
        linarith
      calc ‖w - z‖⁻¹ * ‖u - z‖⁻¹ ≤ ‖w - z‖⁻¹ * (2 * ‖w - z‖⁻¹) := by gcongr
        _ = 2 * (‖w - z‖ ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
    · simp only [k, if_neg h2, norm_zero, mul_zero]
      positivity
  · rw [F_zero_left z w u h1, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => hnn) _

end kernel

section integrals

variable {μ : Measure ℂ} [IsFiniteMeasure μ]

theorem bdd_int {α : Type} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f)
    (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable c (Filter.Eventually.of_forall h)

/-- Bounded measurable functions of three variables. -/
structure Good (H : ℂ → ℂ → ℂ → ℝ) : Prop where
  meas : Measurable fun p : ℂ × ℂ × ℂ => H p.1 p.2.1 p.2.2
  bound : ∃ c, ∀ z w u, |H z w u| ≤ c

theorem Good.inner {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) (z w : ℂ) : Integrable (H z w) μ := by
  obtain ⟨c, hc⟩ := h.bound
  exact bdd_int (h.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) c (hc z w)

theorem Good.pair {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) (z : ℂ) : Integrable (Function.uncurry (H z)) (μ.prod μ) := by
  obtain ⟨c, hc⟩ := h.bound
  exact bdd_int (h.meas.comp (measurable_const.prodMk measurable_id)) c fun p => hc z p.1 p.2

variable (μ) in
theorem Good.outer {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) :
    Measurable (fun p : ℂ × ℂ => ∫ u, H p.1 p.2 u ∂μ) ∧ ∃ c, ∀ z w, |∫ u, H z w u ∂μ| ≤ c := by
  obtain ⟨c, hc⟩ := h.bound
  constructor
  · have h1 : Measurable fun q : (ℂ × ℂ) × ℂ => H q.1.1 q.1.2 q.2 :=
      h.meas.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · exact ⟨c * μ.real Set.univ, fun z w => by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hc z w))⟩

theorem Good.mid {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) (z : ℂ) : Integrable (fun w => ∫ u, H z w u ∂μ) μ := by
  obtain ⟨h1, c, hc⟩ := h.outer μ
  exact bdd_int (h1.comp (measurable_const.prodMk measurable_id)) c (hc z)

theorem Good.outerInt {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) :
    Integrable (Function.uncurry fun z w => ∫ u, H z w u ∂μ) (μ.prod μ) := by
  obtain ⟨h1, c, hc⟩ := h.outer μ
  exact bdd_int h1 c fun p => hc p.1 p.2

theorem Good.last {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) : Integrable (fun z => ∫ w, ∫ u, H z w u ∂μ ∂μ) μ := by
  obtain ⟨h1, c, hc⟩ := h.outer μ
  exact bdd_int (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable (c * μ.real Set.univ)
    fun z => by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hc z))

variable (μ) in
noncomputable def T (H : ℂ → ℂ → ℂ → ℝ) : ℝ := ∫ z, ∫ w, ∫ u, H z w u ∂μ ∂μ ∂μ

theorem T_add {H H' : ℂ → ℂ → ℂ → ℝ} (h : Good H) (h' : Good H') :
    T μ (fun z w u => H z w u + H' z w u) = T μ H + T μ H' := by
  unfold T
  rw [← integral_add h.last h'.last]
  congr 1
  funext z
  rw [← integral_add (h.mid z) (h'.mid z)]
  congr 1
  funext w
  exact integral_add (h.inner z w) (h'.inner z w)

theorem T_swap12 {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) : T μ (fun z w u => H w z u) = T μ H :=
  (integral_integral_swap h.outerInt).symm

theorem T_swap23 {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) : T μ (fun z w u => H z u w) = T μ H := by
  unfold T
  congr 1
  funext z
  exact (integral_integral_swap (h.pair z)).symm

theorem Good.swap12 {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) : Good fun z w u => H w z u := by
  obtain ⟨c, hc⟩ := h.bound
  exact ⟨h.meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd))), c, fun z w u => hc w z u⟩

theorem Good.swap23 {H : ℂ → ℂ → ℂ → ℝ} (h : Good H) : Good fun z w u => H z u w := by
  obtain ⟨c, hc⟩ := h.bound
  exact ⟨h.meas.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.comp measurable_snd))), c, fun z w u => hc z u w⟩

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem goodG : Good (G ε) := ⟨G_meas, _, G_bound hε⟩

theorem goodE : Good (E ε) := ⟨E_meas, _, E_bound hε⟩

theorem curvature_eq : curvature μ ε = 6 * T μ (G ε) := by
  have h1 := goodG hε
  have h2 : T μ (fun z w u => G ε u z w) = T μ (G ε) :=
    (T_swap23 h1.swap12).trans (T_swap12 h1)
  have h3 : curvature μ ε = T μ fun z w u => 2 * (G ε z w u + G ε w z u + G ε u z w) := by
    unfold curvature T
    simp only [curv_eq hε]
  have h4 : (T μ fun z w u => 2 * (G ε z w u + G ε w z u + G ε u z w)) =
      2 * T μ (fun z w u => G ε z w u + G ε w z u + G ε u z w) := by
    unfold T
    simp only [integral_const_mul]
  have h12 : Good fun z w u => G ε z w u + G ε w z u := by
    refine ⟨h1.meas.add h1.swap12.meas, ε⁻¹ * ε⁻¹ + ε⁻¹ * ε⁻¹, fun z w u => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (G_bound hε _ _ _) (G_bound hε _ _ _))
  rw [h3, h4, T_add h12 h1.swap12.swap23, T_add h1 h1.swap12, T_swap12 h1, h2]
  ring

theorem trunc_eq (z : ℂ) : truncCauchy μ ε z = ∫ w, k ε z w ∂μ := by
  have hs : MeasurableSet {w : ℂ | ε < ‖w - z‖} := measurableSet_lt measurable_const (by fun_prop)
  rw [truncCauchy, ← integral_indicator hs]
  congr 1

theorem norm_trunc (z : ℂ) : ‖truncCauchy μ ε z‖ ^ 2 = ∫ w, ∫ u, F ε z w u ∂μ ∂μ := by
  have hm : Measurable (k ε z) := k_meas.comp (measurable_const.prodMk measurable_id)
  have hk : Integrable (k ε z) μ :=
    Integrable.of_bound hm.aestronglyMeasurable ε⁻¹ (Filter.Eventually.of_forall (k_bound hε z))
  have hre : Integrable (fun w => (k ε z w).re) μ := hk.re
  have him : Integrable (fun w => (k ε z w).im) μ := hk.im
  have h1 : (∫ w, k ε z w ∂μ).re = ∫ w, (k ε z w).re ∂μ := (integral_re hk).symm
  have h2 : (∫ w, k ε z w ∂μ).im = ∫ w, (k ε z w).im ∂μ := (integral_im hk).symm
  rw [trunc_eq hε, Complex.sq_norm, Complex.normSq_apply, h1, h2]
  have h3 : ∀ w, ∫ u, F ε z w u ∂μ =
      (k ε z w).re * (∫ u, (k ε z u).re ∂μ) + (k ε z w).im * ∫ u, (k ε z u).im ∂μ := by
    intro w
    unfold F
    rw [integral_add (hre.const_mul _) (him.const_mul _), integral_const_mul, integral_const_mul]
  simp only [h3]
  rw [integral_add (hre.mul_const _) (him.mul_const _), integral_mul_const, integral_mul_const]

theorem dyadic (N : ℕ) (d : ℝ) (hd : ε < d) : (d ^ 2)⁻¹ ≤
    (∑ j ∈ Finset.range N, if d ≤ 2 ^ (j + 1) * ε then ((2 ^ j * ε) ^ 2)⁻¹ else 0) + ((2 ^ N * ε) ^ 2)⁻¹ := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, zero_add, pow_zero, one_mul]
    gcongr
  | succ N ih =>
    by_cases h : d ≤ 2 ^ (N + 1) * ε
    · rw [Finset.sum_range_succ, if_pos h]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : (d ^ 2)⁻¹ ≤ ((2 ^ (N + 1) * ε) ^ 2)⁻¹ := by
        have h2 := (not_le.1 h).le
        gcongr
      refine h1.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => ?_))
      split_ifs <;> positivity

theorem decay {C : ℝ} (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) (z : ℂ) :
    ∫ w, (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) ∂μ ≤ 4 * C / ε := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 1 one_pos
    rw [mul_one] at h
    exact measureReal_nonneg.trans h
  have step : ∀ N : ℕ, ∫ w, (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) ∂μ ≤
      4 * C / ε + (ε ^ 2)⁻¹ * μ.real Set.univ * (1 / 4 : ℝ) ^ N := by
    intro N
    have hi : ∀ j : ℕ, Integrable ((Metric.closedBall z (2 ^ (j + 1) * ε)).indicator
        fun _ => ((2 ^ j * ε) ^ 2)⁻¹) μ :=
      fun j => (integrable_const _).indicator Metric.isClosed_closedBall.measurableSet
    have h1 : ∫ w, (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) ∂μ ≤
        ∫ w, ((∑ j ∈ Finset.range N, (Metric.closedBall z (2 ^ (j + 1) * ε)).indicator
          (fun _ => ((2 ^ j * ε) ^ 2)⁻¹) w) + ((2 ^ N * ε) ^ 2)⁻¹) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => ?_)
        ((integrable_finsetSum _ fun j _ => hi j).add (integrable_const _)) (Filter.Eventually.of_forall fun w => ?_)
      · change (0 : ℝ) ≤ if _ then _ else _
        split_ifs <;> positivity
      · change (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) ≤ _
        split_ifs with h
        · refine (dyadic hε N _ h).trans (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h2 : ‖w - z‖ ≤ 2 ^ (j + 1) * ε
          · rw [if_pos h2, Set.indicator_of_mem (mem_closedBall_iff_norm.2 h2)]
          · rw [if_neg h2, Set.indicator_of_notMem fun h3 => h2 (mem_closedBall_iff_norm.1 h3)]
        · refine add_nonneg (Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
    rw [integral_add (integrable_finsetSum _ fun j _ => hi j) (integrable_const _),
      integral_finsetSum _ fun j _ => hi j, integral_const, smul_eq_mul] at h1
    refine h1.trans (add_le_add ?_ (le_of_eq ?_))
    · have h2 : ∀ j ∈ Finset.range N, ∫ w, (Metric.closedBall z (2 ^ (j + 1) * ε)).indicator
          (fun _ => ((2 ^ j * ε) ^ 2)⁻¹) w ∂μ ≤ 2 * C / ε * (1 / 2 : ℝ) ^ j := by
        intro j _
        rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
        calc μ.real (Metric.closedBall z (2 ^ (j + 1) * ε)) * ((2 ^ j * ε) ^ 2)⁻¹
            ≤ C * (2 ^ (j + 1) * ε) * ((2 ^ j * ε) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (hC z _ (by positivity)) (by positivity)
          _ = 2 * C / ε * (1 / 2 : ℝ) ^ j := by
              rw [one_div, inv_pow, pow_succ]
              field_simp
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      calc 2 * C / ε * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 * C / ε * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
        _ = 4 * C / ε := by ring
    · rw [mul_pow, mul_inv, ← pow_mul, mul_comm N 2, pow_mul, one_div, inv_pow]
      norm_num
      ring
  have hlim : Filter.Tendsto (fun N : ℕ => 4 * C / ε + (ε ^ 2)⁻¹ * μ.real Set.univ * (1 / 4 : ℝ) ^ N)
      Filter.atTop (nhds (4 * C / ε)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul
      ((ε ^ 2)⁻¹ * μ.real Set.univ)).const_add (4 * C / ε)
    rwa [mul_zero, add_zero] at h
  exact ge_of_tendsto' hlim step

theorem error {C : ℝ} (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) :
    |T μ (E ε)| ≤ 8 * C ^ 2 * μ.real Set.univ := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 1 one_pos
    rw [mul_one] at h
    exact measureReal_nonneg.trans h
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun z => ?_)
  have hm : Measurable fun w : ℂ => if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hi : Integrable (fun w : ℂ => if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) μ := by
    refine bdd_int hm (ε ^ 2)⁻¹ fun w => ?_
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      gcongr
    · rw [abs_zero]
      positivity
  have h1 : ∀ w, ‖∫ u, E ε z w u ∂μ‖ ≤ 2 * C * ε * (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) := by
    intro w
    have h2 := norm_integral_le_of_norm_le (μ := μ) (f := E ε z w)
      ((integrable_const (2 * (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0))).indicator
        (Metric.isClosed_closedBall (x := w) (ε := ε)).measurableSet) (Filter.Eventually.of_forall (E_le hε z w))
    refine h2.trans ?_
    rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
    have h3 : 0 ≤ 2 * (if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0) := by
      split_ifs <;> positivity
    refine (mul_le_mul_of_nonneg_right (hC w ε hε) h3).trans (le_of_eq (by ring))
  refine (norm_integral_le_of_norm_le (hi.const_mul (2 * C * ε)) (Filter.Eventually.of_forall h1)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (decay hε hC z) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem part2 {C : ℝ} (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) :
    |∫ z, ‖truncCauchy μ ε z‖ ^ 2 ∂μ - curvature μ ε / 6| ≤ 8 * C ^ 2 * μ.real Set.univ := by
  have h1 : ∫ z, ‖truncCauchy μ ε z‖ ^ 2 ∂μ = T μ (G ε) + T μ (E ε) := by
    rw [← T_add (goodG hε) (goodE hε)]
    unfold T
    simp only [norm_trunc hε, F_eq]
  rw [h1, curvature_eq hε]
  have h2 : T μ (G ε) + T μ (E ε) - 6 * T μ (G ε) / 6 = T μ (E ε) := by ring
  rw [h2]
  exact error hε hC

omit hε in
theorem part3 (A : ℝ → ℝ) (K : NNReal) (hA : LipschitzWith K A) (a b : ℝ) (hab : a ≤ b) (ε : ℝ) (hε : 0 < ε) :
    |∫ z, ‖truncCauchy (graphMeasure A a b) ε z‖ ^ 2 ∂(graphMeasure A a b) - curvature (graphMeasure A a b) ε / 6| ≤
      32 * (b - a) := by
  have hAm : Measurable A := hA.continuous.measurable
  have hm : Measurable fun x : ℝ => (x : ℂ) + (A x : ℂ) * Complex.I := by fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have : IsFiniteMeasure (graphMeasure A a b) := Measure.isFiniteMeasure_map _ _
  have hu : (graphMeasure A a b).real Set.univ = b - a := by
    rw [measureReal_def, graphMeasure, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hC : ∀ (z : ℂ) (r : ℝ), 0 < r → (graphMeasure A a b).real (Metric.closedBall z r) ≤ 2 * r := by
    intro z r hr
    rw [measureReal_def, graphMeasure, Measure.map_apply hm Metric.isClosed_closedBall.measurableSet]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (Measure.restrict_apply_le _ _).trans ?_
    have h1 : (fun x : ℝ => (x : ℂ) + (A x : ℂ) * Complex.I) ⁻¹' Metric.closedBall z r ⊆
        Set.Icc (z.re - r) (z.re + r) := by
      intro x hx
      have h2 : ‖(x : ℂ) + (A x : ℂ) * Complex.I - z‖ ≤ r := mem_closedBall_iff_norm.1 hx
      have h3 := (Complex.abs_re_le_norm _).trans h2
      have h4 : ((x : ℂ) + (A x : ℂ) * Complex.I - z).re = x - z.re := by simp
      rw [h4, abs_le] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [Real.volume_Icc]
    congr 1
    ring
  have h := part2 hε hC
  rw [hu] at h
  refine h.trans (le_of_eq (by ring))

end integrals

end OMA.P432115

theorem OMA.solution : type_of% @OMA.S_mo_432115.main :=
  ⟨OMA.P432115.melnikov, fun _ _ _ hC _ hε => OMA.P432115.part2 hε hC, OMA.P432115.part3⟩
