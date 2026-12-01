import OMAStatements.S_mo_501693
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Filter Set MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology BigOperators Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace symmDiff

namespace OMA.S_mo_501693

private theorem maximum_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (t : ℝ) : absoluteMaximum x ≤ t ↔ ∀ i, |x i| ≤ t := by
  simp [absoluteMaximum, Finset.sup'_le_iff]

private theorem continuous_maximum {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [Nonempty ι] {f : α → ι → ℝ}
    (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => absoluteMaximum (f x)) :=
  Continuous.finset_sup'_apply _ fun i _ => (hf i).abs

private theorem finiteLaws : WithoutGaussianAssumption := by
  classical
  refine ⟨![1, 1, 1, 1, -1, -1, -1, -1], ![2, -2, 0, 0, 0, 0, 0, 0], ?_⟩
  have h : ∀ i : Fin 8, i ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
    intro i
    fin_cases i <;> decide
  have hu : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} :=
    Finset.eq_univ_of_forall h |>.symm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
    rw [hu] <;> decide

/-- Reflecting the second coordinate reverses the off-diagonal covariance and preserves
    the sum of squares. -/
private theorem spectral : SpectralCounterexample := by
  let A : Cov 2 := !![1, 1 / 2; 1 / 2, 1]
  let B : Cov 2 := !![1, -(1 / 2); -(1 / 2), 1]
  let D : Cov 2 := diagonal ![1, -1]
  let L : Vec 2 →L[ℝ] Vec 2 := toEuclideanCLM (𝕜 := ℝ) D
  let μ := multivariateGaussian (0 : Vec 2) A
  have hA : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
    · intro x
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  have hL (x : Vec 2) (i : Fin 2) : L x i = (![1, -1] : Fin 2 → ℝ) i * x i := by
    change ofLp (toEuclideanCLM (𝕜 := ℝ) D x) i = _
    simp only [ofLp_toEuclideanCLM, D, mulVec_diagonal]
  have hmean : (∫ x, x ∂μ) = 0 := integral_id_multivariateGaussian
  refine ⟨μ, L, inferInstance, inferInstance, inferInstance, hmean, ?_, A, B, ?_, ?_, ?_, ?_⟩
  · rw [L.integral_comp_comm IsGaussian.integrable_fun_id, hmean, map_zero]
  · intro i
    fin_cases i <;> norm_num [A, B]
  · intro i j
    refine ⟨covariance_eval_multivariateGaussian hA i j, ?_⟩
    simp_rw [hL]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_multivariateGaussian hA i j]
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  · have hD : (A - B)ᴴ * (A - B) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply]
    have hn := l2_opNorm_conjTranspose_mul_self (A - B)
    rw [hD, norm_one] at hn
    nlinarith [norm_nonneg (A - B)]
  · congr 1
    funext x
    simp only [Fin.sum_univ_two, hL]
    norm_num

private theorem normalInterval (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) ≤ b - a := by
  have hd (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have he : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hs
    simpa [gaussianPDFReal] using
      (mul_le_one₀ hi (Real.exp_pos _).le he)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hf : IntegrableOn (gaussianPDFReal 0 1) (Icc a b) :=
    (integrable_gaussianPDFReal _ _).integrableOn
  have hg : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ x in Icc a b, (1 : ℝ) := integral_mono hf hg hd
    _ = b - a := by simp [Measure.real, Real.volume_Icc, sub_nonneg.mpr hab]

/-- Couple the Gaussian vectors through their positive square roots and bound the mass
    of each threshold band by the sum of its one-coordinate Gaussian probabilities. -/
private theorem fixed : FixedDimension := by
  classical
  intro d hd S T hS hdiag hT hentry e he
  let γ := stdGaussian (Vec d)
  let R (M : Cov d) := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)
  let f (M : Cov d) (x : Vec d) := absoluteMaximum (fun i => R M x i)
  have hc (M : Cov d) : Continuous (f M) :=
    continuous_maximum fun i => (EuclideanSpace.proj i).continuous.comp (R M).continuous
  have hmap (M : Cov d) : multivariateGaussian (0 : Vec d) M = γ.map (R M) := by
    simp [multivariateGaussian, γ, R]
  have hCDF (M : Cov d) (t : ℝ) :
      maximumCDF M t = γ.real {x | f M x ≤ t} := by
    rw [maximumCDF, hmap, Measure.map_map]
    · have hmeas : Measurable (f M) := (hc M).measurable
      have := Measure.isProbabilityMeasure_map (μ := γ) hmeas.aemeasurable
      change cdf (γ.map (f M)) t = _
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic]
      rfl
    · exact (continuous_maximum (fun i => (EuclideanSpace.proj i).continuous)).measurable
    · exact (R M).continuous.measurable
  have hmat : Tendsto T atTop (𝓝 S) := tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun j => hentry i j
  have hsqrt : Tendsto (fun n => CFC.sqrt (T n)) atTop (𝓝 (CFC.sqrt S)) :=
    (CFC.continuousOn_sqrt _ hS.nonneg).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmat
        (Eventually.of_forall fun n => (hT n).nonneg))
  have hpoint (x : Vec d) : Tendsto (fun n => f (T n) x) atTop (𝓝 (f S x)) := by
    have hcont : Continuous (fun M : Cov d =>
        absoluteMaximum (fun i => toEuclideanCLM (𝕜 := ℝ) M x i)) := by
      apply continuous_maximum
      intro i
      change Continuous (fun M : Cov d => (M *ᵥ ofLp x) i)
      exact continuous_pi_iff.mp (continuous_id.matrix_mulVec continuous_const) i
    exact hcont.continuousAt.tendsto.comp hsqrt
  let a := e / (8 * ((d : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hsmall : (d : ℝ) * (4 * a) ≤ e / 2 := by
    dsimp [a]
    have hden : 0 < 8 * ((d : ℝ) + 1) := by positivity
    rw [show (d : ℝ) * (4 * (e / (8 * ((d : ℝ) + 1)))) =
        ((d : ℝ) * 4 * e) / (8 * ((d : ℝ) + 1)) by ring, div_le_iff₀ hden]
    nlinarith
  let bad (n : ℕ) := {x | a ≤ |f (T n) x - f S x|}
  have hbad : Tendsto (fun n => γ.real (bad n)) atTop (𝓝 0) := by
    have h := tendstoInMeasure_of_tendsto_ae
      (μ := γ) (fun n => (hc (T n)).aestronglyMeasurable) (ae_of_all _ hpoint)
    simpa only [bad, Real.dist_eq] using tendstoInMeasure_iff_measureReal_dist.mp h a ha
  have hcoord (i : Fin d) : MeasurePreserving (fun x => R S x i) γ (gaussianReal 0 1) := by
    have hp := measurePreserving_eval_multivariateGaussian (μ := (0 : Vec d)) hS (i := i)
    rw [hmap] at hp
    refine ⟨((EuclideanSpace.proj i).continuous.comp
      (R S).continuous).measurable, ?_⟩
    change γ.map ((fun x : Vec d => x i) ∘ R S) = _
    rw [← Measure.map_map (f := R S) (g := fun x : Vec d => x i) (by fun_prop)
      (R S).continuous.measurable, hp.map_eq]
    simp [hdiag]
  have hband (t : ℝ) : γ.real {x | |f S x - t| ≤ a} ≤ (d : ℝ) * (4 * a) := by
    let J := Icc (t - a) (t + a) ∪ Icc (-(t + a)) (-(t - a))
    let C (i : Fin d) := (fun x => R S x i) ⁻¹' J
    have hsub : {x | |f S x - t| ≤ a} ⊆ ⋃ i, C i := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i => |R S x i|)
      change |f S x - t| ≤ a at hx
      change f S x = |R S x i| at hi
      rw [hi, abs_le] at hx
      apply mem_iUnion.2 ⟨i, ?_⟩
      change R S x i ∈ J
      by_cases h : 0 ≤ R S x i
      · rw [abs_of_nonneg h] at hx
        exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [abs_of_neg (lt_of_not_ge h)] at hx
        exact Or.inr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    calc
      _ ≤ γ.real (⋃ i, C i) := measureReal_mono hsub
      _ ≤ ∑ i, γ.real (C i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin d, (4 * a) := by
        apply Finset.sum_le_sum
        intro i _
        have hm : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
        have hpre : γ.real (C i) = (gaussianReal 0 1).real J := by
          simp only [measureReal_def, C, (hcoord i).measure_preimage hm.nullMeasurableSet]
        rw [hpre]
        have h₁ := normalInterval (t - a) (t + a) (by linarith)
        have h₂ := normalInterval (-(t + a)) (-(t - a)) (by linarith)
        exact (measureReal_union_le _ _).trans (by linarith)
      _ = _ := by simp
  filter_upwards [hbad.eventually (gt_mem_nhds (show (0 : ℝ) < e / 2 by positivity))]
    with n hn t
  rw [hCDF, hCDF]
  let E (M : Cov d) := {x | f M x ≤ t}
  have hE (M : Cov d) : MeasurableSet (E M) := measurableSet_le (hc M).measurable measurable_const
  have hsub : E (T n) ∆ E S ⊆ {x | |f S x - t| ≤ a} ∪ bad n := by
    intro x hx
    by_cases h : x ∈ bad n
    · exact Or.inr h
    · left
      change ¬a ≤ |f (T n) x - f S x| at h
      have hdiff := abs_lt.mp (lt_of_not_ge h)
      change |f S x - t| ≤ a
      rw [abs_le]
      rcases hx with hx | hx
      · change f (T n) x ≤ t ∧ ¬ f S x ≤ t at hx
        exact ⟨by linarith [lt_of_not_ge hx.2], by linarith [hx.1, hdiff.1]⟩
      · change f S x ≤ t ∧ ¬ f (T n) x ≤ t at hx
        exact ⟨by linarith [lt_of_not_ge hx.2, hdiff.2], by linarith [hx.1]⟩
  apply (abs_measureReal_sub_le_measureReal_symmDiff (hE _).nullMeasurableSet
    (hE _).nullMeasurableSet).trans_lt
  apply (measureReal_mono hsub).trans_lt
  apply (measureReal_union_le _ _).trans_lt
  linarith [(hband t).trans hsmall]

private noncomputable def gaussianProduct : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private instance : IsProbabilityMeasure gaussianProduct :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => gaussianReal 0 1)))

private noncomputable def block (m : ℕ) (ω : ℕ → ℝ) : Vec (m + 1) :=
  toLp 2 (fun i : Fin (m + 1) => ω i)

private theorem blockLaw (m : ℕ) :
    HasLaw (block m) (stdGaussian (Vec (m + 1))) gaussianProduct := by
  have heval : Measurable (fun (ω : ℕ → ℝ) (i : Fin (m + 1)) => ω i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hlp : Measurable (toLp 2 : (Fin (m + 1) → ℝ) → Vec (m + 1)) :=
    PiLp.continuous_toLp 2 _ |>.measurable
  refine ⟨(hlp.comp heval).aemeasurable, ?_⟩
  change gaussianProduct.map (toLp 2 ∘ fun (ω : ℕ → ℝ) (i : Fin (m + 1)) => ω i) = _
  rw [← Measure.map_map hlp heval, gaussianProduct,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi,
    map_pi_eq_stdGaussian]

private noncomputable def score {m : ℕ} (u : Fin (m + 1) → ℝ) : Vec (m + 1) →L[ℝ] ℝ :=
  innerSL ℝ (toLp 2 u)

private theorem score_apply {m : ℕ} (u : Fin (m + 1) → ℝ) (z : Vec (m + 1)) :
    score u z = ∑ j, u j * z j := by
  simp [score, innerSL_apply_apply, PiLp.inner_apply, mul_comm]

private theorem scoreMean {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (∫ ω, score u (block m ω) ∂gaussianProduct) = 0 := by
  change gaussianProduct[(score u) ∘ block m] = 0
  rw [(blockLaw m).integral_comp (score u).continuous.aestronglyMeasurable,
    (score u).integral_comp_comm IsGaussian.integrable_fun_id, integral_id_stdGaussian, map_zero]

private theorem scoreCov {m : ℕ} (u v : Fin (m + 1) → ℝ) :
    cov[fun ω => score u (block m ω), fun ω => score v (block m ω); gaussianProduct] =
      ∑ j, u j * v j := by
  rw [(blockLaw m).covariance_fun_comp (score u).continuous.aemeasurable
    (score v).continuous.aemeasurable]
  change cov[fun z : Vec (m + 1) => ⟪toLp 2 u, z⟫,
    fun z : Vec (m + 1) => ⟪toLp 2 v, z⟫; stdGaussian (Vec (m + 1))] = _
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  change ⟪(toLp 2 u : Vec (m + 1)), toLp 2 v⟫ = _
  simp [PiLp.inner_apply, mul_comm]

private theorem scoreGaussian {m : ℕ} (u : (Fin m → Bool) → Fin (m + 1) → ℝ) :
    HasGaussianLaw (fun ω i => score (u i) (block m ω)) gaussianProduct :=
  (blockLaw m).hasGaussianLaw.map_fun (ContinuousLinearMap.pi fun i => score (u i))

private def sign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def perturbation (m : ℕ) : ℝ := 2 / ((m : ℝ) + 1)

private noncomputable def common (m : ℕ) : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1)

private noncomputable def baseWeights (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cons 1 (fun _ => 0)

private noncomputable def signedWeights {m : ℕ} (i : Fin m → Bool) : Fin (m + 1) → ℝ :=
  Fin.cons (common m) (fun j => perturbation m * sign (i j))

private theorem normalization (m : ℕ) : common m ^ 2 + (m : ℝ) * perturbation m ^ 2 = 1 := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold common perturbation
  field_simp
  ring

private theorem absWeights (m : ℕ) (i j : Fin m → Bool) :
    |(∑ k, signedWeights i k * signedWeights j k) - 1| ≤ 8 / ((m : ℝ) + 1) := by
  have hsum : (∑ k, signedWeights i k * signedWeights j k) - 1 =
      ∑ k : Fin m, perturbation m ^ 2 * (sign (i k) * sign (j k) - 1) := by
    have hprod (k : Fin m) : (perturbation m * sign (i k)) *
        (perturbation m * sign (j k)) = perturbation m ^ 2 * (sign (i k) * sign (j k)) := by ring
    simp only [Fin.sum_univ_succ, signedWeights, Fin.cons_zero, Fin.cons_succ, hprod,
      mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [normalization m]
  rw [hsum]
  calc
    _ ≤ ∑ k : Fin m, |perturbation m ^ 2 * (sign (i k) * sign (j k) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, 2 * perturbation m ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      cases i k <;> cases j k <;> norm_num [sign]
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, perturbation]
      have h : 0 < (m : ℝ) + 1 := by positivity
      field_simp
      linarith

private theorem signedScore {m : ℕ} (i : Fin m → Bool) (ω : ℕ → ℝ) :
    score (signedWeights i) (block m ω) =
      common m * ω 0 + perturbation m * ∑ k : Fin m, sign (i k) * ω (k + 1) := by
  simp [score_apply, Fin.sum_univ_succ, signedWeights, block, Finset.mul_sum, mul_assoc]

/-- The two sign patterns aligned and antialigned with the noise give a lower bound
    for the maximum by the scaled sum of absolute noise coordinates. -/
private theorem maximum_signedScore (m : ℕ) (ω : ℕ → ℝ) (t : ℝ)
    (ht : absoluteMaximum (fun i : Fin m → Bool => score (signedWeights i) (block m ω)) ≤ t) :
    perturbation m * (∑ k ∈ Finset.range m, |ω (k + 1)|) ≤ t := by
  let i : Fin m → Bool := fun k => decide (0 ≤ ω (k + 1))
  let j : Fin m → Bool := fun k => !i k
  have hi (k : Fin m) : sign (i k) * ω (k + 1) = |ω (k + 1)| := by
    by_cases h : 0 ≤ ω (k + 1)
    · simp [sign, i, h, abs_of_nonneg h]
    · simp [sign, i, h, abs_of_neg (lt_of_not_ge h)]
  have hj (k : Fin m) : sign (j k) * ω (k + 1) = -|ω (k + 1)| := by
    by_cases h : 0 ≤ ω (k + 1)
    · simp [sign, i, j, h, abs_of_nonneg h]
    · simp [sign, i, j, h, abs_of_neg (lt_of_not_ge h)]
  have h₁ := abs_le.mp ((maximum_le_iff _ _).mp ht i)
  have h₂ := abs_le.mp ((maximum_le_iff _ _).mp ht j)
  simp only [signedScore, hi, hj, Finset.sum_neg_distrib, mul_neg] at h₁ h₂
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => |ω (k + 1)|)]
  linarith [h₁.2, h₂.1]

private theorem normalPositive {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioo a b) := by
  by_contra! h
  have hz := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero (show
    gaussianReal 0 1 (Ioo a b) = 0 from le_antisymm h bot_le)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  linarith

private theorem absNormalIntegrable : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
  IsGaussian.integrable_fun_id.abs

private theorem absNormalMeanPositive : 0 < ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
  rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) absNormalIntegrable]
  apply (normalPositive (show (1 : ℝ) < 2 by norm_num)).trans_le
  apply measure_mono
  intro x hx
  exact abs_ne_zero.mpr (by linarith [hx.1])

private theorem absSums :
    ∀ᵐ ω ∂gaussianProduct, Tendsto
      (fun m => perturbation m * ∑ k ∈ Finset.range m, |ω (k + 1)|) atTop
      (𝓝 (2 * ∫ x : ℝ, |x| ∂gaussianReal 0 1)) := by
  let Z (k : ℕ) (ω : ℕ → ℝ) := |ω (k + 1)|
  have hp (k : ℕ) : MeasurePreserving (fun ω => ω k) gaussianProduct (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ k
  have hm (k : ℕ) : Measurable (Z k) := (hp _).measurable.abs
  have hi : Integrable (Z 0) gaussianProduct :=
    (hp 1).integrable_comp_of_integrable absNormalIntegrable
  have hindep : iIndepFun Z gaussianProduct := by
    exact (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => |x|)
      (fun _ => measurable_id.abs)).precomp Nat.succ_injective
  have hmap (k : ℕ) :
      gaussianProduct.map (Z k) = (gaussianReal 0 1).map (fun x => |x|) := by
    change gaussianProduct.map ((fun x : ℝ => |x|) ∘ fun ω => ω (k + 1)) = _
    have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
    rw [← Measure.map_map habs (hp (k + 1)).measurable, (hp (k + 1)).map_eq]
  have hid (k : ℕ) : IdentDistrib (Z k) (Z 0) gaussianProduct gaussianProduct :=
    ⟨(hm k).aemeasurable, (hm 0).aemeasurable, (hmap k).trans (hmap 0).symm⟩
  have hmean : (∫ ω, Z 0 ω ∂gaussianProduct) = ∫ x : ℝ, |x| ∂gaussianReal 0 1 :=
    (hp 1).hasLaw.integral_comp absNormalIntegrable.aestronglyMeasurable
  filter_upwards [strong_law_ae_real Z hi (fun _ _ h => hindep.indepFun h) hid] with ω hω
  rw [hmean] at hω
  have hscale := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul 2
  have hlim := hscale.mul hω
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : (m : ℝ) + 1 ≠ 0 := by positivity
  dsimp [perturbation, Z]
  field_simp

private theorem growing : GrowingDimension := by
  classical
  let X (m : ℕ) (ω : ℕ → ℝ) (_ : Fin m → Bool) := score (baseWeights m) (block m ω)
  let Y (m : ℕ) (ω : ℕ → ℝ) (i : Fin m → Bool) := score (signedWeights i) (block m ω)
  let t := (∫ x : ℝ, |x| ∂gaussianReal 0 1)
  let p := (gaussianReal 0 1).real (Icc (-t) t)
  have ht : 0 < t := absNormalMeanPositive
  have hp : 0 < p := by
    apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h
    exact (normalPositive (show -t < t by linarith)).ne'
      (measure_mono_null Ioo_subset_Icc_self h)
  refine ⟨gaussianProduct, X, Y, (fun m => 8 / ((m : ℝ) + 1)), t, p,
    inferInstance, hp, ?_, ?_, ?_, ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
    simpa [div_eq_mul_inv] using h
  · intro m _
    have hx (i j : Fin m → Bool) :
        cov[fun ω => X m ω i, fun ω => X m ω j; gaussianProduct] = 1 := by
      dsimp only [X]
      rw [scoreCov]
      simp [baseWeights, Fin.sum_univ_succ]
    have hy (i : Fin m → Bool) :
        cov[fun ω => Y m ω i, fun ω => Y m ω i; gaussianProduct] = 1 := by
      dsimp only [Y]
      rw [scoreCov, Fin.sum_univ_succ]
      simp only [signedWeights, Fin.cons_zero, Fin.cons_succ]
      have h (k : Fin m) : (perturbation m * sign (i k)) * (perturbation m * sign (i k)) =
          perturbation m ^ 2 := by cases i k <;> simp [sign] <;> ring
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_two]
      exact normalization m
    refine ⟨scoreGaussian (fun _ => baseWeights m), scoreGaussian signedWeights,
      fun i => ⟨scoreMean _, scoreMean _, hx i i, hy i⟩, ?_⟩
    intro i j
    rw [hx i j]
    dsimp only [Y]
    rw [scoreCov]
    exact absWeights m i j
  · intro m
    have hbase (ω : ℕ → ℝ) : score (baseWeights m) (block m ω) = ω 0 := by
      simp [score_apply, baseWeights, block, Fin.sum_univ_succ]
    have hset : {ω | absoluteMaximum (X m ω) ≤ t} =
        (fun ω : ℕ → ℝ => ω 0) ⁻¹' Icc (-t) t := by
      ext ω
      simp [maximum_le_iff, X, hbase, abs_le]
    have he : MeasurePreserving (fun ω : ℕ → ℝ => ω 0) gaussianProduct (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi _ 0
    rw [hset]
    change (gaussianProduct ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Icc (-t) t)).toReal = p
    rw [he.measure_preimage measurableSet_Icc.nullMeasurableSet]
    rfl
  · let E (m : ℕ) := {ω | absoluteMaximum (Y m ω) ≤ t}
    have hE (m : ℕ) : MeasurableSet (E m) := by
      apply measurableSet_le _ measurable_const
      apply (continuous_maximum (f := Y m) ?_).measurable
      intro i
      exact (score (signedWeights i)).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (j : ℕ)))
    have hzero : Tendsto (fun m => gaussianProduct (E m)) atTop (𝓝 0) := by
      rw [← measure_empty (μ := gaussianProduct)]
      apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        MeasurableSet.empty hE
      filter_upwards [absSums] with ω hω
      filter_upwards [hω.eventually (lt_mem_nhds (show t < 2 * t by linarith))] with m hm
      simp only [mem_empty_iff_false, iff_false]
      intro h
      exact (not_le_of_gt hm) (maximum_signedScore m ω t h)
    exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).2 hzero

end OMA.S_mo_501693

theorem OMA.solution : type_of% @OMA.S_mo_501693.main :=
  ⟨OMA.S_mo_501693.spectral, OMA.S_mo_501693.fixed, OMA.S_mo_501693.growing,
    OMA.S_mo_501693.finiteLaws⟩
