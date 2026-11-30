import OMAStatements.S_mo_486182
import Mathlib

/-! Disproof of the n^(-2) rate (d = 1, cov = 1, theta = 1): conditionally on x0 in [a, a+1],
Markov gives the other weights summing to at most 2 n exp(x0^2/2) with probability 1/2, so
n^2 E F_n is at least a^2 exp(a^2/2 - a - 1/2)/54, unbounded in a. -/

namespace OMA.P_mo_486182

open MeasureTheory ProbabilityTheory Real

noncomputable def fR {n : ℕ} (y : Fin (n + 1) → ℝ) : ℝ :=
  (exp (y 0 * y 0) * y 0 / ∑ i, exp (y 0 * y i)) ^ 2

noncomputable abbrev G : Measure ℝ := gaussianReal 0 1

lemma fR_nonneg {n : ℕ} (y : Fin (n + 1) → ℝ) : 0 ≤ fR y := by
  unfold fR; positivity

lemma fR_le {n : ℕ} (y : Fin (n + 1) → ℝ) : fR y ≤ y 0 ^ 2 := by
  unfold fR
  have h0 : exp (y 0 * y 0) ≤ ∑ i, exp (y 0 * y i) :=
    Finset.single_le_sum (f := fun i => exp (y 0 * y i)) (fun i _ => (exp_pos _).le)
      (Finset.mem_univ 0)
  have hp := exp_pos (y 0 * y 0)
  have hS : 0 < ∑ i, exp (y 0 * y i) := lt_of_lt_of_le hp h0
  rw [div_pow, div_le_iff₀ (by positivity), mul_pow]
  have : exp (y 0 * y 0) ^ 2 ≤ (∑ i, exp (y 0 * y i)) ^ 2 := pow_le_pow_left₀ hp.le h0 2
  nlinarith [sq_nonneg (y 0)]

lemma fR_meas (n : ℕ) : Measurable (fun y : Fin (n + 1) → ℝ => fR y) := by
  unfold fR; fun_prop

lemma cons_meas (n : ℕ) : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  have := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
  convert this using 1
  ext p : 1
  simp [MeasurableEquiv.piFinSuccAbove]; rfl

lemma integrable_prodF (n : ℕ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => fR (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ))
      (G.prod (Measure.pi fun _ : Fin n => G)) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  refine (hsq.comp_fst _).mono' ((fR_meas n).comp (cons_meas n)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_of_nonneg (fR_nonneg _)]
  simpa using fR_le (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)

lemma split (n : ℕ) :
    ∫ y, fR y ∂(Measure.pi fun _ : Fin (n + 1) => G)
      = ∫ t, (∫ z, fR (Fin.cons t z : Fin (n + 1) → ℝ) ∂(Measure.pi fun _ : Fin n => G)) ∂G := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => G) 0).symm
  rw [← hmp.integral_comp', ← integral_prod _ (integrable_prodF n)]
  congr 1
  ext p
  simp [MeasurableEquiv.piFinSuccAbove]; rfl

lemma integrable_inner (n : ℕ) :
    Integrable (fun t => ∫ z, fR (Fin.cons t z : Fin (n + 1) → ℝ)
      ∂(Measure.pi fun _ : Fin n => G)) G :=
  (integrable_prodF n).integral_prod_left

lemma prob_Icc (a : ℝ) (ha : 0 ≤ a) :
    exp (-(a + 1) ^ 2 / 2) / 3 ≤ G.real (Set.Icc a (a + 1)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have hvol : (volume.restrict (Set.Icc a (a + 1))).real Set.univ = 1 := by
    simp [measureReal_def]
  calc exp (-(a + 1) ^ 2 / 2) / 3 = ∫ x in Set.Icc a (a + 1), exp (-(a + 1) ^ 2 / 2) / 3 := by
        rw [setIntegral_const]; simp [measureReal_def]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const (by simp) ) (integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Icc fun x hx => ?_
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hpi : √(2 * π) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
      have hpi0 : 0 < √(2 * π) := by positivity
      have hx2 : x ^ 2 ≤ (a + 1) ^ 2 := by nlinarith [hx.1, hx.2]
      have he : exp (-(a + 1) ^ 2 / 2) ≤ exp (-x ^ 2 / 2) := exp_le_exp.2 (by linarith)
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
      rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hpi0]
      nlinarith [exp_pos (-(a + 1) ^ 2 / 2), exp_pos (-x ^ 2 / 2)]

lemma inner_bound (a : ℝ) (ha : 1 ≤ a) (n : ℕ) (hn : exp ((a + 1) ^ 2 / 2) ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc a (a + 1)) :
    a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) ≤
      ∫ z, fR (Fin.cons t z : Fin (n + 1) → ℝ) ∂(Measure.pi fun _ : Fin n => G) := by
  set P := Measure.pi fun _ : Fin n => G with hP
  set M := exp (t ^ 2 / 2) with hM
  set T : (Fin n → ℝ) → ℝ := fun z => ∑ j, exp (t * z j) with hT
  have hint1 : Integrable (fun x : ℝ => exp (t * x)) G := integrable_exp_mul_gaussianReal t
  have hT_int : Integrable T P :=
    integrable_finsetSum _ fun j _ => integrable_comp_eval (μ := fun _ : Fin n => G) (i := j) (f := fun x : ℝ => exp (t * x)) hint1
  have hmgf : ∫ x, exp (t * x) ∂G = M := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simp only [mgf, id] at this
    rw [this]; simp [hM]
  have hT_eq : ∫ z, T z ∂P = n * M := by
    rw [hT, integral_finsetSum _ fun j _ => integrable_comp_eval (μ := fun _ : Fin n => G) (i := j) (f := fun x : ℝ => exp (t * x)) hint1]
    simp_rw [integral_comp_eval (μ := fun _ : Fin n => G) (f := fun x : ℝ => exp (t * x))
      hint1.aestronglyMeasurable]
    rw [hmgf]; simp
  have ht1 : 1 ≤ t := le_trans ha ht.1
  have hn1 : (1 : ℝ) ≤ n := le_trans (one_le_exp (by positivity)) hn
  have hMpos : 0 < M := exp_pos _
  have hMn : M ≤ n := le_trans (exp_le_exp.2 (by nlinarith [ht.1, ht.2])) hn
  have hTnn : ∀ z, 0 ≤ T z := fun z => Finset.sum_nonneg fun j _ => (exp_pos _).le
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hTnn) hT_int
    (2 * n * M)
  rw [hT_eq] at hmk
  have hmeasT : Measurable T := by rw [hT]; fun_prop
  have hA : 1 / 2 ≤ P.real {z | T z < 2 * n * M} := by
    have hset : {z | T z < 2 * n * M} = {z | 2 * n * M ≤ T z}ᶜ := by ext; simp
    rw [hset, measureReal_compl (measurableSet_le measurable_const hmeasT), probReal_univ]
    have hpos : 0 < (n : ℝ) * M := by positivity
    nlinarith
  set c := a ^ 2 * exp (a ^ 2) / (9 * (n : ℝ) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z, T z < 2 * n * M → c ≤ fR (Fin.cons t z : Fin (n + 1) → ℝ) := by
    intro z hz
    have hf : fR (Fin.cons t z : Fin (n + 1) → ℝ) = (exp (t * t) * t / (exp (t * t) + T z)) ^ 2 := by
      simp [fR, Fin.sum_univ_succ, hT]
    rw [hf]
    have hMM : exp (t * t) = M * M := by rw [hM, ← exp_add]; ring_nf
    have hD : 0 < exp (t * t) + T z := by positivity
    have h1 : M * t / (3 * n) ≤ exp (t * t) * t / (exp (t * t) + T z) := by
      rw [div_le_div_iff₀ (by positivity) hD, hMM]
      have : exp (t * t) + T z ≤ 3 * n * M := by rw [hMM]; nlinarith
      rw [hMM] at this
      have ht0 : 0 ≤ M * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this ht0]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    refine le_trans ?_ h2
    rw [hc, div_pow, mul_pow, sq M, ← hMM]
    have : exp (a ^ 2) ≤ exp (t * t) := exp_le_exp.2 (by nlinarith [ht.1])
    have ha2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul ha2 this (exp_pos _).le (by positivity)
    nlinarith [sq_nonneg (n : ℝ)]
  have hmeasS : MeasurableSet {z | T z < 2 * n * M} := measurableSet_lt hmeasT measurable_const
  have hFint : Integrable (fun z => fR (Fin.cons t z : Fin (n + 1) → ℝ)) P := by
    refine (integrable_const (t ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((fR_meas n).comp ((cons_meas n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (fR_nonneg _)]
      simpa using fR_le (Fin.cons t z : Fin (n + 1) → ℝ)
  calc a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) = c * (1 / 2) := by rw [hc]; field_simp; ring
    _ ≤ c * P.real {z | T z < 2 * n * M} := mul_le_mul_of_nonneg_left hA hc0
    _ = ∫ z, {z | T z < 2 * n * M}.indicator (fun _ => c) z ∂P := by
        rw [integral_indicator hmeasS, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator hmeasS) hFint fun z => ?_
        by_cases hz : z ∈ {z | T z < 2 * n * M}
        · rw [Set.indicator_of_mem hz]; exact hpt z hz
        · rw [Set.indicator_of_notMem hz]; exact fR_nonneg _

lemma reduce (n : ℕ) :
    ∫ x, OMA.S_mo_486182.softmaxSq (n := n) (1 : Matrix (Fin 1) (Fin 1) ℝ) x
      ∂(Measure.pi fun _ : Fin (n + 1) => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      = ∫ y, fR y ∂(Measure.pi fun _ : Fin (n + 1) => G) := by
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) G := by
    have := measurePreserving_eval_multivariateGaussian (μ := 0) (i := (0 : Fin 1))
      Matrix.PosSemidef.one
    simpa using this
  have hmp := measurePreserving_pi (fun _ : Fin (n + 1) =>
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => G) (fun _ => h1)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (fR_meas n).aestronglyMeasurable]
  congr 1
  ext x
  simp [OMA.S_mo_486182.softmaxSq, fR]
lemma inner_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ ∫ z, fR (Fin.cons t z : Fin (n + 1) → ℝ) ∂(Measure.pi fun _ : Fin n => G) :=
  integral_nonneg fun _ => fR_nonneg _

lemma lower (a : ℝ) (ha : 1 ≤ a) (n : ℕ) (hn : exp ((a + 1) ^ 2 / 2) ≤ n) :
    a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) * (exp (-(a + 1) ^ 2 / 2) / 3) ≤
      ∫ y, fR y ∂(Measure.pi fun _ : Fin (n + 1) => G) := by
  rw [split]
  have hc : 0 ≤ a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) := by positivity
  calc a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) * (exp (-(a + 1) ^ 2 / 2) / 3)
      ≤ a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) * G.real (Set.Icc a (a + 1)) :=
        mul_le_mul_of_nonneg_left (prob_Icc a (by linarith)) hc
    _ = ∫ t, (Set.Icc a (a + 1)).indicator
          (fun _ => a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2)) t ∂G := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator measurableSet_Icc)
          (integrable_inner n) fun t => ?_
        by_cases ht : t ∈ Set.Icc a (a + 1)
        · rw [Set.indicator_of_mem ht]; exact inner_bound a ha n hn t ht
        · rw [Set.indicator_of_notMem ht]; exact inner_nonneg n t

theorem final : ¬ (∀ d : ℕ, 0 < d → ∀ cov theta : Matrix (Fin d) (Fin d) ℝ,
      cov.PosDef → ∃ C : ℝ,
          ∀ n : ℕ,
            (∫ x, OMA.S_mo_486182.softmaxSq (n := n) theta x
              ∂(Measure.pi (fun _ : Fin (n + 1) => multivariateGaussian 0 cov))) ≤
              C / ((n : ℝ) + 1) ^ 2) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos 1 1 Matrix.PosDef.one
  set a : ℝ := 200 * |C| + 10 with ha_def
  have hC0 := abs_nonneg C
  have ha : 1 ≤ a := by linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (exp ((a + 1) ^ 2 / 2))
  have hn1 : (1 : ℝ) ≤ n := le_trans (one_le_exp (by positivity)) hn
  have h1 := hC n
  rw [reduce] at h1
  have h2 := lower a ha n hn
  have hE : exp (a ^ 2) * exp (-(a + 1) ^ 2 / 2) = exp (a ^ 2 + (-(a + 1) ^ 2 / 2)) :=
    (exp_add _ _).symm
  have hE2 := add_one_le_exp (a ^ 2 + (-(a + 1) ^ 2 / 2))
  have h3 : C / ((n : ℝ) + 1) ^ 2 ≤ |C| / (n : ℝ) ^ 2 := by
    apply div_le_div₀ hC0 (le_abs_self C) (by positivity) (by nlinarith)
  have key : (a ^ 2 * (exp (a ^ 2) * exp (-(a + 1) ^ 2 / 2)) / 54) / (n : ℝ) ^ 2 ≤
      |C| / (n : ℝ) ^ 2 := by
    calc _ = a ^ 2 * exp (a ^ 2) / (18 * (n : ℝ) ^ 2) * (exp (-(a + 1) ^ 2 / 2) / 3) := by
            field_simp; ring
      _ ≤ _ := h2.trans (h1.trans h3)
  rw [div_le_div_iff_of_pos_right (by positivity)] at key
  rw [hE] at key
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hpos : 0 ≤ a ^ 2 + (-(a + 1) ^ 2 / 2) + 1 := by nlinarith
  nlinarith [mul_le_mul ha2 hE2 hpos (by positivity)]

end OMA.P_mo_486182

theorem OMA.solution : type_of% @OMA.S_mo_486182.main := OMA.P_mo_486182.final
