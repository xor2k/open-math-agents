import OMAStatements.S_arxiv_1905_08515

open OMA.S_arxiv_1905_08515
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace OMA.S_arxiv_1905_08515

lemma gaussian_shift_bound {v : ℝ≥0} (hv : v ≠ 0) (t m : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, t ^ 2 * (v : ℝ) + (x - m) ^ 2 ≤ x ^ 2) :
    gaussianReal 0 v s ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) * gaussianReal m v s := by
  have hvpos : 0 < (v : ℝ) := by
    exact_mod_cast (show 0 < v from pos_iff_ne_zero.mpr hv)
  have hd : 0 < 2 * (v : ℝ) := mul_pos (by norm_num) hvpos
  let k := Real.exp (-(t ^ 2) / 2)
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have hg : IntegrableOn (fun x => k * gaussianPDFReal m v x) s volume :=
    ((integrable_gaussianPDFReal m v).const_mul k).integrableOn
  have hle : (∫ x in s, gaussianPDFReal 0 v x) ≤
      ∫ x in s, k * gaussianPDFReal m v x := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn hg hs ?_
    intro x hx
    have hexp : -(x - 0) ^ 2 / (2 * (v : ℝ)) ≤
        -(t ^ 2) / 2 + -(x - m) ^ 2 / (2 * (v : ℝ)) := by
      apply (div_le_iff₀ hd).2
      have heq : (-(t ^ 2) / 2 + -(x - m) ^ 2 / (2 * (v : ℝ))) *
          (2 * (v : ℝ)) = -(t ^ 2 * (v : ℝ) + (x - m) ^ 2) := by
        field_simp [ne_of_gt hvpos] <;> ring
      rw [heq, sub_zero]
      exact neg_le_neg (h x hx)
    simp only [k, gaussianPDFReal_def]
    rw [mul_left_comm (Real.exp (-(t ^ 2) / 2)), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  rw [integral_const_mul] at hle
  change gaussianReal 0 v s ≤ ENNReal.ofReal k * gaussianReal m v s
  rw [gaussianReal_apply_eq_integral 0 hv s, gaussianReal_apply_eq_integral m hv s,
    ← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal hle

lemma centered_gaussian_abs_tail (v : ℝ≥0) (c t : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) (hvbound : (v : ℝ) ≤ c ^ 2) :
    gaussianReal 0 v {x : ℝ | c * t ≤ |x|} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  classical
  by_cases ht0 : t = 0
  · subst t
    simpa using
      (measure_mono (subset_univ {x : ℝ | c * 0 ≤ |x|}) :
        gaussianReal 0 v {x : ℝ | c * 0 ≤ |x|} ≤ gaussianReal 0 v univ)
  let a := c * t
  have htpos : 0 < t := lt_of_le_of_ne ht (fun h => ht0 h.symm)
  have ha : 0 < a := mul_pos hc htpos
  by_cases hv : v = 0
  · subst v
    have hzero : (0 : ℝ) ∉ {x : ℝ | c * t ≤ |x|} := by
      change ¬ a ≤ |(0 : ℝ)|
      simpa only [abs_zero] using (not_le_of_gt ha)
    rw [gaussianReal_zero_var, Measure.dirac_apply, Set.indicator_of_notMem hzero]
    exact zero_le
  let q := ENNReal.ofReal (Real.exp (-(t ^ 2) / 2))
  have hvariance : t ^ 2 * (v : ℝ) ≤ a ^ 2 := by
    calc
      t ^ 2 * (v : ℝ) ≤ t ^ 2 * c ^ 2 :=
        mul_le_mul_of_nonneg_left hvbound (sq_nonneg t)
      _ = a ^ 2 := by
        change t ^ 2 * c ^ 2 = (c * t) ^ 2
        ring
  have hright : gaussianReal 0 v (Ici a) ≤ q * gaussianReal a v (Ici a) := by
    refine gaussian_shift_bound hv t a measurableSet_Ici ?_
    intro x hx
    change a ≤ x at hx
    nlinarith only [hvariance, mul_nonneg ha.le (sub_nonneg.mpr hx)]
  have hleft : gaussianReal 0 v (Iic (-a)) ≤ q * gaussianReal (-a) v (Iic (-a)) := by
    refine gaussian_shift_bound hv t (-a) measurableSet_Iic ?_
    intro x hx
    change x ≤ -a at hx
    nlinarith only [hvariance, mul_nonneg ha.le (sub_nonneg.mpr hx)]
  have hmap (y : ℝ) :
      Measure.map (fun x : ℝ => x + y) (gaussianReal 0 v) = gaussianReal y v := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := v) y)
  have hmeas (y : ℝ) : Measurable (fun x : ℝ => x + y) :=
    measurable_id.add measurable_const
  have hright_shift : gaussianReal a v (Ici a) = gaussianReal 0 v (Ici 0) := by
    rw [← hmap a, Measure.map_apply (hmeas a) measurableSet_Ici]
    refine congrArg (fun s : Set ℝ => gaussianReal 0 v s) ?_
    ext x
    change (a ≤ x + a) ↔ (0 ≤ x)
    constructor <;> intro hx <;> linarith only [hx]
  have hleft_shift : gaussianReal (-a) v (Iic (-a)) = gaussianReal 0 v (Iic 0) := by
    rw [← hmap (-a), Measure.map_apply (hmeas (-a)) measurableSet_Iic]
    refine congrArg (fun s : Set ℝ => gaussianReal 0 v s) ?_
    ext x
    change (x + -a ≤ -a) ↔ (x ≤ 0)
    constructor <;> intro hx <;> linarith only [hx]
  have hhalves : gaussianReal 0 v (Ici 0) + gaussianReal 0 v (Iic 0) = 1 := by
    have hboundary : gaussianReal 0 v (Iic 0) = gaussianReal 0 v (Iio 0) := by
      rw [gaussianReal_apply_eq_integral 0 hv (Iic 0),
        gaussianReal_apply_eq_integral 0 hv (Iio 0), integral_Iic_eq_integral_Iio]
    rw [hboundary]
    simpa only [Set.compl_Ici, measure_univ] using
      (measure_add_measure_compl (μ := gaussianReal 0 v)
        (show MeasurableSet (Ici (0 : ℝ)) from measurableSet_Ici))
  have hevent : {x : ℝ | c * t ≤ |x|} = Ici a ∪ Iic (-a) := by
    ext x
    change (a ≤ |x|) ↔ (a ≤ x ∨ x ≤ -a)
    rw [le_abs]
    refine or_congr Iff.rfl ?_
    constructor <;> intro hx <;> linarith only [hx]
  rw [hevent]
  change gaussianReal 0 v (Ici a ∪ Iic (-a)) ≤ q
  calc
    _ ≤ gaussianReal 0 v (Ici a) + gaussianReal 0 v (Iic (-a)) :=
      measure_union_le _ _
    _ ≤ q * gaussianReal a v (Ici a) + q * gaussianReal (-a) v (Iic (-a)) :=
      add_le_add hright hleft
    _ = q := by rw [hright_shift, hleft_shift, ← mul_add, hhalves, mul_one]

end OMA.S_arxiv_1905_08515

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι mΩ mX iF P hP ν u Z c t hc ht hu hZ hLaw
  classical
  let s : Set ℝ := {x | c * t ≤ |x|}
  let E : ι → Set Ω := fun i => (Z i) ⁻¹' s
  let q := ENNReal.ofReal (Real.exp (-(t ^ 2) / 2))
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hE (i : ι) : P (E i) ≤ q := by
    have hv : ((‖u i‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ c ^ 2 := by
      rw [NNReal.coe_pow]
      change ‖u i‖ ^ 2 ≤ c ^ 2
      exact pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
    calc
      P (E i) = (P.map (Z i)) s := (Measure.map_apply (hZ i) hs).symm
      _ = gaussianReal 0 (‖u i‖₊ ^ 2) s := by rw [hLaw i]
      _ ≤ q := centered_gaussian_abs_tail _ c t hc ht hv
  have hevent : {ω : Ω | ∃ i, c * t ≤ |Z i ω|} = ⋃ i, E i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_preimage, s]
  rw [hevent]
  change P (⋃ i, E i) ≤ (Fintype.card ι : ℝ≥0∞) * q
  calc
    P (⋃ i, E i) ≤ ∑' i, P (E i) := measure_iUnion_le E
    _ = ∑ i, P (E i) := tsum_fintype _
    _ ≤ ∑ _i : ι, q := Finset.sum_le_sum (fun i _ => hE i)
    _ = (Fintype.card ι : ℝ≥0∞) * q := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
