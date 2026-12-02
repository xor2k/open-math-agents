import OMAStatements.S_mo_368865
import Mathlib

open MeasureTheory Set OMA.S_mo_368865

namespace OMA.S_mo_368865

private noncomputable def box (S : Set ℝ) : ℝ → ℝ :=
  S.indicator (fun _ => 1)

private lemma box_admissible {S : Set ℝ} (hS : IsCompact S) : Admissible (box S) := by
  refine ⟨⟨measurable_const.indicator hS.measurableSet,
    (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_ne_top),
    ?_, ⟨1, ?_⟩⟩, HasCompactSupport.intro hS ?_⟩
  · intro t
    by_cases ht : t ∈ S <;> simp [box, ht]
  · intro t
    by_cases ht : t ∈ S <;> simp [box, ht]
  · intro t ht
    simp [box, ht]

private lemma admissible_mix {u w : ℝ → ℝ} (hu : Admissible u) (hw : Admissible w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Admissible (fun t => a * u t + b * w t) := by
  obtain ⟨⟨hmu, hiu, hnu, Cu, hCu⟩, hsu⟩ := hu
  obtain ⟨⟨hmw, hiw, hnw, Cw, hCw⟩, hsw⟩ := hw
  refine ⟨⟨(measurable_const.mul hmu).add (measurable_const.mul hmw),
    (hiu.const_mul a).add (hiw.const_mul b),
    fun t => add_nonneg (mul_nonneg ha (hnu t)) (mul_nonneg hb (hnw t)),
    ⟨a * Cu + b * Cw, fun t => add_le_add (mul_le_mul_of_nonneg_left (hCu t) ha)
      (mul_le_mul_of_nonneg_left (hCw t) hb)⟩⟩, ?_⟩
  exact (hsu.mul_left (f := fun _ => a)).add (hsw.mul_left (f := fun _ => b))

private lemma box_mul (S : Set ℝ) (F : ℝ → ℝ) :
    (fun t => box S t * F t) = S.indicator F := by
  ext t
  by_cases ht : t ∈ S <;> simp [box, ht]

private lemma integral_box_mul {S : Set ℝ} (hS : MeasurableSet S) (F : ℝ → ℝ)
    (μ : Measure ℝ) :
    (∫ t, box S t * F t ∂μ) = ∫ t in S, F t ∂μ := by
  rw [box_mul, integral_indicator hS]

private lemma integral_box_mix {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    (∫ t, (a * box S t + b * box T t) * F t) =
      a * (∫ t in S, F t) + b * (∫ t in T, F t) := by
  have intBox {U : Set ℝ} (hU : IsCompact U) (c : ℝ) :
      Integrable (fun t => c * (box U t * F t)) volume := by
    apply Integrable.const_mul _ c
    rw [box_mul, integrable_indicator_iff hU.measurableSet]
    exact hF.continuousOn.integrableOn_compact hU
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (intBox hS a) (intBox hT b), integral_const_mul, integral_const_mul,
    integral_box_mul hS.measurableSet, integral_box_mul hT.measurableSet]

private lemma integral_continuous_mix {S : Set ℝ} (hS : IsCompact S)
    {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (a b : ℝ) :
    (∫ t in S, a * F t + b * G t) = a * (∫ t in S, F t) + b * (∫ t in S, G t) := by
  rw [integral_add ((hF.const_mul a).continuousOn.integrableOn_compact hS)
    ((hG.const_mul b).continuousOn.integrableOn_compact hS),
    integral_const_mul, integral_const_mul]

private lemma integral_Icc_pos {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : Continuous F) (hp : ∀ t ∈ Icc a b, 0 < F t) :
    0 < ∫ t in Icc a b, F t := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] F :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hp t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hF.integrableOn_Icc]
  have hsupport : Function.support F ∩ Icc a b = Icc a b :=
    inter_eq_right.mpr fun t ht => (hp t ht).ne'
  rwa [hsupport, Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]

private noncomputable def frequencies : Set ℝ := Icc 1 (9 / 8)
private noncomputable def overlap : Set ℝ := Icc 0 (Real.pi / 8)
private noncomputable def positiveBand : Set ℝ := Icc (Real.pi / 4) (Real.pi / 2)
private noncomputable def negativeBand : Set ℝ := Icc (5 * Real.pi / 4) (3 * Real.pi / 2)

private lemma frequencies_pos : frequencies ⊆ Ioi 0 :=
  fun _ h => lt_of_lt_of_le zero_lt_one h.1

private noncomputable def inner (S : Set ℝ) (x y : ℝ) : ℝ :=
  ∫ z in S, K x y z

private noncomputable def middle (S : Set ℝ) (x : ℝ) : ℝ :=
  ∫ y in overlap, inner S x y

private noncomputable def response (S : Set ℝ) : ℝ :=
  ∫ x in frequencies, middle S x

private lemma continuous_kernel : Continuous (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) := by
  unfold K
  fun_prop

private lemma continuous_inner {S : Set ℝ} (hS : IsCompact S) :
    Continuous (fun p : ℝ × ℝ => inner S p.1 p.2) := by
  exact continuous_parametric_integral_of_continuous continuous_kernel hS

private lemma continuous_middle {S : Set ℝ} (hS : IsCompact S) : Continuous (middle S) := by
  exact continuous_parametric_integral_of_continuous (continuous_inner hS) isCompact_Icc

private lemma continuous_kernel_slice (x y : ℝ) : Continuous (K x y) :=
  continuous_kernel.comp (by fun_prop : Continuous (fun z : ℝ => ((x, y), z)))

private lemma continuous_inner_slice {S : Set ℝ} (hS : IsCompact S) (x : ℝ) :
    Continuous (inner S x) :=
  (continuous_inner hS).comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))

private lemma integral_frequency_box (F : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), box frequencies x * F x) = ∫ x in frequencies, F x := by
  rw [integral_box_mul (by exact measurableSet_Icc), Measure.restrict_restrict
    (by exact measurableSet_Icc), inter_eq_left.mpr frequencies_pos]

private lemma aone_mix {S : Set ℝ} (hS : IsCompact S) (a b : ℝ) :
    Aone (box frequencies) (box overlap) (fun t => a * box overlap t + b * box S t) =
      a * response overlap + b * response S := by
  have hz (x y : ℝ) :
      (∫ z, (a * box overlap z + b * box S z) * K x y z) =
        a * inner overlap x y + b * inner S x y :=
    integral_box_mix isCompact_Icc hS (continuous_kernel_slice x y) a b
  have hy (x : ℝ) : (∫ y, box overlap y * (a * inner overlap x y + b * inner S x y)) =
      a * middle overlap x + b * middle S x := by
    rw [integral_box_mul (by exact measurableSet_Icc)]
    exact integral_continuous_mix (S := overlap) isCompact_Icc
      (continuous_inner_slice (S := overlap) isCompact_Icc x) (continuous_inner_slice hS x) a b
  unfold Aone
  simp_rw [hz, hy]
  rw [integral_frequency_box]
  exact integral_continuous_mix (S := frequencies) isCompact_Icc
    (continuous_middle (S := overlap) isCompact_Icc) (continuous_middle hS) a b

private lemma azero_mix {S : Set ℝ} (hdis : ∀ t ∈ overlap, t ∉ S) (a b : ℝ) :
    Azero (box frequencies) (box overlap) (fun t => a * box overlap t + b * box S t) =
      a * (Real.pi / 8) * (1 / 8) := by
  have heq : (fun t => box overlap t * (a * box overlap t + b * box S t)) =
      fun t => box overlap t * a := by
    funext t
    by_cases ht : t ∈ overlap
    · simp [box, ht, hdis t ht]
    · simp [box, ht]
  unfold Azero
  rw [heq, integral_frequency_box,
    integral_box_mul (S := overlap) measurableSet_Icc (fun _ => a) volume,
    setIntegral_const (s := overlap) a, setIntegral_const]
  change volume.real frequencies * (volume.real overlap * a) = _
  unfold frequencies overlap
  rw [Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 9 / 8),
    Real.volume_real_Icc_of_le (by positivity : 0 ≤ Real.pi / 8)]
  ring

private lemma signed_response_pos {l r q : ℝ} (hlr : l < r)
    (hK : ∀ x ∈ frequencies, ∀ y ∈ overlap, ∀ z ∈ Icc l r, 0 < q * K x y z) :
    0 < q * response (Icc l r) := by
  unfold response middle inner
  simp_rw [← integral_const_mul]
  have hmid : Continuous (fun x => ∫ y in overlap, ∫ z in Icc l r, q * K x y z) := by
    simpa only [integral_const_mul, middle, inner] using
      (continuous_middle (S := Icc l r) isCompact_Icc).const_mul q
  refine integral_Icc_pos (by norm_num : (1 : ℝ) < 9 / 8) hmid ?_
  intro x hx
  have hin : Continuous (fun y => ∫ z in Icc l r, q * K x y z) := by
    simpa only [integral_const_mul, inner] using
      (continuous_inner_slice (S := Icc l r) isCompact_Icc x).const_mul q
  refine integral_Icc_pos (by positivity : 0 < Real.pi / 8) hin ?_
  intro y hy
  exact integral_Icc_pos hlr ((continuous_kernel_slice x y).const_mul q)
    (fun z hz => hK x hx y hy z hz)

/- On the two outer bands the sinc argument lies in the first positive and
first negative lobes, respectively, throughout the frequency and overlap intervals. -/
private lemma positive_response : 0 < response positiveBand := by
  have hpi := Real.pi_pos
  have hp : 0 < 1 * response positiveBand := by
    refine signed_response_pos (by linarith : Real.pi / 4 < Real.pi / 2) ?_
    intro x hx y hy z hz
    have hx0 : 0 < x := frequencies_pos hx
    have hd : 0 < z - y := by linarith [hz.1, hy.2]
    have ht := mul_pos hx0 hd
    have hu : x * (z - y) ≤ (9 / 8) * (Real.pi / 2) :=
      mul_le_mul hx.2 (by linarith [hz.2, hy.1]) hd.le (by norm_num)
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
    rw [one_mul, K, Real.sinc_of_ne_zero ht.ne']
    exact mul_pos (div_pos hx0 hpi) (div_pos hsin ht)
  simpa only [one_mul] using hp

private lemma negative_response : response negativeBand < 0 := by
  have hpi := Real.pi_pos
  have hp : 0 < (-1) * response negativeBand := by
    refine signed_response_pos (by linarith : 5 * Real.pi / 4 < 3 * Real.pi / 2) ?_
    intro x hx y hy z hz
    have hx0 : 0 < x := frequencies_pos hx
    have hd : 0 < z - y := by linarith [hz.1, hy.2]
    have ht := mul_pos hx0 hd
    have hl := mul_le_mul_of_nonneg_right hx.1 hd.le
    have hu : x * (z - y) ≤ (9 / 8) * (3 * Real.pi / 2) :=
      mul_le_mul hx.2 (by linarith [hz.2, hy.1]) hd.le (by norm_num)
    have hsin : Real.sin (x * (z - y)) < 0 := by
      have hh := Real.sin_pos_of_pos_of_lt_pi
        (x := x * (z - y) - Real.pi) (by linarith [hz.1, hy.2]) (by linarith)
      have hh' := Real.sin_add_pi (x * (z - y) - Real.pi)
      rw [sub_add_cancel] at hh'
      linarith
    rw [neg_one_mul, neg_pos, K, Real.sinc_of_ne_zero ht.ne']
    exact mul_neg_of_pos_of_neg (div_pos hx0 hpi) (div_neg_of_neg_of_pos hsin ht)
  rwa [neg_one_mul, neg_pos] at hp

end OMA.S_mo_368865

theorem OMA.solution : type_of% @OMA.S_mo_368865.main := by
  intro s hs v
  let a := s * 64 / Real.pi
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hscale : a * (Real.pi / 8) * (1 / 8) = s := by
    dsimp [a]
    field_simp [Real.pi_ne_zero]
    ring
  -- Adding a disjoint interval keeps the overlap fixed and changes the sinc integral linearly.
  have realize (S : Set ℝ) (hS : IsCompact S) (hdis : ∀ t ∈ overlap, t ∉ S)
      (b : ℝ) (hb : 0 ≤ b) (hvalue : a * response overlap + b * response S = v) :
      ∃ f g h : ℝ → ℝ,
        Input f ∧ Admissible g ∧ Admissible h ∧ Azero f g h = s ∧ Aone f g h = v := by
    have hf := box_admissible (S := frequencies) isCompact_Icc
    have hg := box_admissible (S := overlap) isCompact_Icc
    exact ⟨box frequencies, box overlap, fun t => a * box overlap t + b * box S t,
      hf.1, hg, admissible_mix hg (box_admissible hS) ha hb,
      (azero_mix hdis a b).trans hscale, (aone_mix hS a b).trans hvalue⟩
  let d := v - a * response overlap
  have hpi := Real.pi_pos
  by_cases hd : 0 ≤ d
  · have hp := positive_response
    refine realize positiveBand isCompact_Icc ?_ (d / response positiveBand)
      (div_nonneg hd hp.le) ?_
    · intro t ht hz
      linarith [ht.2, hz.1]
    · rw [div_mul_cancel₀ _ hp.ne']
      dsimp [d]
      ring
  · have hn := negative_response
    refine realize negativeBand isCompact_Icc ?_ (d / response negativeBand)
      (div_nonneg_of_nonpos (le_of_not_ge hd) hn.le) ?_
    · intro t ht hz
      linarith [ht.2, hz.1]
    · rw [div_mul_cancel₀ _ hn.ne]
      dsimp [d]
      ring
