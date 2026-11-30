import OMAStatements.S_mo_287363
import Mathlib

namespace OMA.P_mo_287363
open Real

lemma cosh_sqrt_hasSum (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => t ^ n / ((2 * n).factorial : ℝ)) (cosh (√t)) := by
  have h := Real.hasSum_cosh (√t)
  convert h using 2 with n
  rw [pow_mul, sq_sqrt ht]

lemma cosh_sqrt_convex (a c p q : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    cosh (√(p * a + q * c)) ≤ p * cosh (√a) + q * cosh (√c) := by
  have hs : 0 ≤ p * a + q * c := by positivity
  have h1 := cosh_sqrt_hasSum _ hs
  have h2 := ((cosh_sqrt_hasSum a ha).mul_left p).add ((cosh_sqrt_hasSum c hc).mul_left q)
  refine hasSum_le (fun n => ?_) h1 h2
  have hcv := (convexOn_pow n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hc) hp hq hpq
  simp only [smul_eq_mul] at hcv
  have hf : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  show _ ≤ p * (a ^ n / _) + q * (c ^ n / _)
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hcv hf.le

lemma key {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x e : E) (b : ℝ)
    (he : ‖e‖ ≤ b) :
    cosh ‖x + e‖ ≤ cosh ‖x‖ * cosh b + inner ℝ x e * (sinh ‖x‖ * sinh b / (b * ‖x‖)) := by
  have hb : 0 ≤ b := le_trans (norm_nonneg e) he
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    have : e = 0 := norm_le_zero_iff.mp he
    subst this
    simp
  by_cases hx : x = 0
  · subst hx
    simp only [zero_add, norm_zero, cosh_zero, one_mul, inner_zero_left, zero_mul, add_zero]
    rw [Real.cosh_le_cosh, abs_of_nonneg (norm_nonneg e), abs_of_nonneg hb]
    exact he
  set r := ‖x‖ with hr_def
  have hr : 0 < r := norm_pos_iff.mpr hx
  set t := inner ℝ x e with ht_def
  have hat : |t| ≤ r * b := by
    calc |t| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
      _ ≤ r * b := mul_le_mul_of_nonneg_left he hr.le
  have hrb : 0 < r * b := mul_pos hr hbpos
  set θ := t / (r * b) with hθ
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hrb]; exact le_trans (le_abs_self t) hat
  have hθ2 : -1 ≤ θ := by
    rw [hθ, le_div_iff₀ hrb]; have := neg_abs_le t; linarith
  have hp : 0 ≤ (1 + θ) / 2 := by linarith
  have hq : 0 ≤ (1 - θ) / 2 := by linarith
  have hpq : (1 + θ) / 2 + (1 - θ) / 2 = 1 := by ring
  have hθt : θ * (r * b) = t := by rw [hθ]; field_simp
  have hsq : ‖x + e‖ ^ 2 ≤ (1 + θ) / 2 * (r + b) ^ 2 + (1 - θ) / 2 * (r - b) ^ 2 := by
    rw [norm_add_sq_real]
    have : ‖e‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg e) he 2
    nlinarith
  have step1 : cosh ‖x + e‖ ≤ cosh (√((1 + θ) / 2 * (r + b) ^ 2 + (1 - θ) / 2 * (r - b) ^ 2)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← Real.sqrt_sq (norm_nonneg (x + e))]
    exact Real.sqrt_le_sqrt hsq
  have step2 := cosh_sqrt_convex ((r + b) ^ 2) ((r - b) ^ 2) _ _ (sq_nonneg _) (sq_nonneg _)
    hp hq hpq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.cosh_abs, Real.cosh_abs,
    Real.cosh_add, Real.cosh_sub] at step2
  refine le_trans step1 (le_trans step2 (le_of_eq ?_))
  rw [← hθt]
  field_simp
  ring

end OMA.P_mo_287363


namespace OMA.P_mo_287363

open MeasureTheory Filter Real

/-- inner product with a bounded predictable factor integrates to zero -/
lemma integral_inner_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (G ε : Ω → EuclideanSpace ℝ (Fin d)) (hG : StronglyMeasurable[m] G)
    (hε : Integrable ε μ) (h0 : μ[ε | m] =ᵐ[μ] 0)
    (hint : Integrable (fun ω => inner ℝ (G ω) (ε ω)) μ) :
    ∫ ω, inner ℝ (G ω) (ε ω) ∂μ = 0 := by
  have h1 := condExp_bilin_of_stronglyMeasurable_left (m := m) (μ := μ)
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))) hG hint hε
  rw [← integral_condExp hm]
  change ∫ x, μ[fun ω => (innerSL ℝ (G ω)) (ε ω) | m] x ∂μ = 0
  rw [integral_congr_ae h1]
  have : (fun ω => (innerSL ℝ (G ω)) ((μ[ε | m]) ω)) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with ω hω
    simp [hω]
  rw [integral_congr_ae this]
  simp

end OMA.P_mo_287363

namespace OMA.P_mo_287363
open Real

lemma abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_le]
  constructor
  · have := Real.sinh_lt_cosh (-x)
    rw [Real.sinh_neg, Real.cosh_neg] at this
    linarith
  · exact (Real.sinh_lt_cosh x).le

lemma inner_term_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x e : E) (b : ℝ)
    (he : ‖e‖ ≤ b) :
    |inner ℝ x e * (sinh ‖x‖ * sinh b / (b * ‖x‖))| ≤ cosh ‖x‖ * |sinh b| := by
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) he
  rcases hb0.eq_or_lt with hb | hb
  · subst hb; simp
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx]; simp
  have hi : |inner ℝ x e| ≤ ‖x‖ * b :=
    (abs_real_inner_le_norm x e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hpos : 0 < b * ‖x‖ := mul_pos hb hx
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hpos]
  calc |inner ℝ x e| * (|sinh ‖x‖| * |sinh b| / (b * ‖x‖))
      ≤ (‖x‖ * b) * (|sinh ‖x‖| * |sinh b| / (b * ‖x‖)) :=
        mul_le_mul_of_nonneg_right hi (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpos.le)
    _ = |sinh ‖x‖| * |sinh b| := by field_simp
    _ ≤ cosh ‖x‖ * |sinh b| :=
        mul_le_mul_of_nonneg_right (abs_sinh_le_cosh _) (abs_nonneg _)

end OMA.P_mo_287363

namespace OMA.P_mo_287363

open MeasureTheory Filter Real

lemma induct {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d N : ℕ) (ℱ : Filtration ℕ m)
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → ℝ)
    (h : ∀ i < N, StronglyMeasurable[ℱ (i+1)] (ε i) ∧ Integrable (ε i) μ ∧
          μ[ε i | ℱ i] =ᵐ[μ] 0 ∧ ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ B i) (l : ℝ) (hl : 0 < l) :
    ∀ n ≤ N, Integrable (fun ω => cosh (l * ‖∑ i ∈ Finset.range n, ε i ω‖)) μ ∧
      ∫ ω, cosh (l * ‖∑ i ∈ Finset.range n, ε i ω‖) ∂μ ≤
        ∏ i ∈ Finset.range n, cosh (l * B i) := by
  have hall : ∀ᵐ ω ∂μ, ∀ i, i < N → ‖ε i ω‖ ≤ B i := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < N
    · filter_upwards [(h i hi).2.2.2] with ω hω _ using hω
    · exact ae_of_all _ (fun ω h' => absurd h' hi)
  have hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (fun ω => ∑ i ∈ Finset.range n, ε i ω) := by
    intro n hn
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact ((h i (by omega)).1).mono (ℱ.mono (by omega))
  have hbd : ∀ n ≤ N, ∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range n, ε i ω‖ ≤ ∑ i ∈ Finset.range n, B i := by
    intro n hn
    filter_upwards [hall] with ω hω
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hω i (by simp at hi; omega))
  have hint : ∀ n ≤ N, Integrable (fun ω => cosh (l * ‖∑ i ∈ Finset.range n, ε i ω‖)) μ := by
    intro n hn
    refine Integrable.of_bound ?_ (cosh (l * ∑ i ∈ Finset.range n, B i)) ?_
    · exact ((continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
        ((hmeas n hn).mono (ℱ.le n))).aestronglyMeasurable
    · filter_upwards [hbd n hn] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _), cosh_le_cosh]
      have h0 : 0 ≤ l * ‖∑ i ∈ Finset.range n, ε i ω‖ := by positivity
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans (by gcongr))]
      gcongr
  intro n hn
  refine ⟨hint n hn, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < N := by omega
    set Sn : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ i ∈ Finset.range n, ε i ω with hSn
    set K : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => sinh ‖l • x‖ * sinh (l * B n) / (l * B n * ‖l • x‖) with hK
    set G : Ω → EuclideanSpace ℝ (Fin d) := fun ω => (l * l * K (Sn ω)) • Sn ω with hG
    have hnorm : ∀ v : EuclideanSpace ℝ (Fin d), ‖l • v‖ = l * ‖v‖ := by
      intro v; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    have heq : ∀ ω, inner ℝ (G ω) (ε n ω) = inner ℝ (l • Sn ω) (l • ε n ω) * K (Sn ω) := by
      intro ω
      simp only [hG, real_inner_smul_left, real_inner_smul_right]
      ring
    have hpt : ∀ᵐ ω ∂μ, cosh (l * ‖∑ i ∈ Finset.range (n+1), ε i ω‖) ≤
        cosh (l * ‖Sn ω‖) * cosh (l * B n) + inner ℝ (G ω) (ε n ω) := by
      filter_upwards [hall] with ω hω
      have hk := key (l • Sn ω) (l • ε n ω) (l * B n)
        (by rw [hnorm]; exact mul_le_mul_of_nonneg_left (hω n hn') hl.le)
      rw [heq]
      calc cosh (l * ‖∑ i ∈ Finset.range (n+1), ε i ω‖) = cosh ‖l • Sn ω + l • ε n ω‖ := by
            rw [Finset.sum_range_succ, ← smul_add, hnorm]
        _ ≤ _ := hk
        _ = _ := by rw [show cosh ‖l • Sn ω‖ = cosh (l * ‖Sn ω‖) by rw [hnorm]]
    have hGm : StronglyMeasurable[ℱ n] G := by
      have hg : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (l * l * K x) • x) := by
        simp only [hK]
        fun_prop
      exact (hg.comp (hmeas n hn'.le).measurable).stronglyMeasurable
    have hGint : Integrable (fun ω => inner ℝ (G ω) (ε n ω)) μ := by
      refine Integrable.of_bound ?_ (cosh (l * ∑ i ∈ Finset.range n, B i) * |sinh (l * B n)|) ?_
      · exact (hGm.mono (ℱ.le n)).aestronglyMeasurable.inner (h n hn').2.1.aestronglyMeasurable
      · filter_upwards [hall, hbd n hn'.le] with ω hω hb
        rw [Real.norm_eq_abs, heq]
        refine (inner_term_bound _ _ _ (by rw [hnorm]; exact mul_le_mul_of_nonneg_left (hω n hn') hl.le)).trans ?_
        gcongr
        rw [cosh_le_cosh, hnorm]
        have h0 : 0 ≤ l * ‖Sn ω‖ := by positivity
        rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans (by gcongr))]
        gcongr
    have hzero := integral_inner_zero (ℱ.le n) G (ε n) hGm (h n hn').2.1 (h n hn').2.2.1 hGint
    calc ∫ ω, cosh (l * ‖∑ i ∈ Finset.range (n+1), ε i ω‖) ∂μ
        ≤ ∫ ω, (cosh (l * ‖Sn ω‖) * cosh (l * B n) + inner ℝ (G ω) (ε n ω)) ∂μ :=
          integral_mono_ae (hint (n+1) hn) (((hint n hn'.le).mul_const _).add hGint) hpt
      _ = (∫ ω, cosh (l * ‖Sn ω‖) ∂μ) * cosh (l * B n) := by
          rw [integral_add ((hint n hn'.le).mul_const _) hGint, hzero, integral_mul_const, add_zero]
      _ ≤ (∏ i ∈ Finset.range n, cosh (l * B i)) * cosh (l * B n) := by
          exact mul_le_mul_of_nonneg_right (ih hn'.le) (cosh_pos _).le
      _ = ∏ i ∈ Finset.range (n+1), cosh (l * B i) := (Finset.prod_range_succ _ _).symm

end OMA.P_mo_287363

open OMA.P_mo_287363 MeasureTheory Real in
theorem OMA.solution : type_of% @OMA.S_mo_287363.main := by
  refine ⟨2, two_pos, ?_⟩
  intro Ω m μ _ d N ℱ ε B h r hr
  set V := ∑ i ∈ Finset.range N, B i ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hV0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  set l := r / V with hl
  have hlpos : 0 < l := div_pos hr hpos
  obtain ⟨hI, hE⟩ := induct μ d N ℱ ε B h l hlpos N le_rfl
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (cosh_pos _).le) hI
    (cosh (l * r))
  have hsub : μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
      μ.real {ω | cosh (l * r) ≤ cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖)} := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [cosh_le_cosh, abs_of_pos (mul_pos hlpos hr), abs_of_nonneg (by positivity)]
    gcongr
  have hprod : ∏ i ∈ Finset.range N, cosh (l * B i) ≤ exp (r ^ 2 / V / 2) := by
    calc ∏ i ∈ Finset.range N, cosh (l * B i) ≤ ∏ i ∈ Finset.range N, exp ((l * B i) ^ 2 / 2) :=
          Finset.prod_le_prod (fun i _ => (cosh_pos _).le) (fun i _ => cosh_le_exp_half_sq _)
      _ = exp (∑ i ∈ Finset.range N, (l * B i) ^ 2 / 2) := (exp_sum _ _).symm
      _ = exp (r ^ 2 / V / 2) := by
          congr 1
          rw [← Finset.sum_div]
          simp_rw [mul_pow]
          rw [← Finset.mul_sum, ← hV, hl]
          field_simp
  set q := r ^ 2 / V with hq
  have hq0 : 0 ≤ q := by positivity
  have hlr : l * r = q := by rw [hl, hq]; ring
  have hcosh : exp q / 2 ≤ cosh q := by
    rw [cosh_eq]
    have := (exp_pos (-q)).le
    linarith
  have hfin : -(r ^ 2) / (4 * V) = -(q / 4) := by rw [hq]; ring
  rw [hfin]
  rw [hlr] at hmk hsub
  have hcpos : 0 < cosh q := cosh_pos _
  have key2 : exp (q / 2) ≤ 2 * exp (-(q / 4)) * cosh q := by
    have h1 : exp (q / 2) ≤ exp (-(q / 4)) * exp q := by
      rw [← exp_add]; apply exp_le_exp.mpr; linarith
    have h2 : exp (-(q / 4)) * exp q ≤ exp (-(q / 4)) * (2 * cosh q) := by
      gcongr; linarith
    linarith
  have hmain : μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} * cosh q ≤
      2 * exp (-(q / 4)) * cosh q := by
    calc _ ≤ μ.real {ω | cosh q ≤ cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖)} * cosh q := by
          gcongr
      _ ≤ ∫ ω, cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖) ∂μ := by linarith
      _ ≤ exp (q / 2) := hE.trans hprod
      _ ≤ _ := key2
  exact le_of_mul_le_mul_right hmain hcpos
