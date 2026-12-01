import OMAStatements.S_mo_479412
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators ENNReal Topology

namespace OMA.Mo479412

open S_mo_479412

private noncomputable abbrev E : Measure ℝ := expMeasure 1
private noncomputable abbrev W : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => E
private noncomputable abbrev B : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => stepLaw

local instance : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos

private theorem two_inv_add : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by simpa [one_div] using ENNReal.add_halves 1

local instance : IsProbabilityMeasure stepLaw := by
  constructor
  simpa [stepLaw, Measure.add_apply, Measure.smul_apply] using two_inv_add

private theorem step_singleton (b : Bool) : stepLaw {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [stepLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']

private def takeFin {X : Type*} (k : ℕ) (x : ℕ → X) : Fin k → X :=
  fun i => x i

private theorem prefix_law {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (takeFin k) (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : Fin k => μ)) := by
  constructor
  · exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  · rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective

private def cumulative {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), a j

private theorem fin_prefix_sum {X : Type*} [AddCommMonoid X] {k : ℕ}
    (i : Fin k) (f : ℕ → X) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), f j =
      ∑ j ∈ Finset.range (i.val + 1), f j := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  refine Finset.sum_nbij' (fun j : Fin k => j.val)
    (fun n : ℕ => ⟨n % k, Nat.mod_lt _ hk⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjk : j < k := by have := i.isLt; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change j % k ≤ i.val
    rw [Nat.mod_eq_of_lt hjk]
    omega
  · intro j _
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  · intro j _
    rfl

private theorem partial_prefix {k : ℕ} (x : ℕ → ℝ) (i : Fin k) :
    cumulative (takeFin k x) i = arrival (x, fun _ => false) (i.val + 1) :=
  fin_prefix_sum i x

private theorem word_prefix {k : ℕ} (z : ℤ) (x : ℕ → Bool) (i : Fin k) :
    wordSite z (takeFin k x) i = site z (fun _ => 0, x) (i.val + 1) := by
  unfold wordSite site takeFin
  exact congrArg (z + ·) (fin_prefix_sum i (fun j => if x j then (1 : ℤ) else -1))

/- The passage from waiting times to arrival times is lower triangular with unit diagonal. -/
private def cumMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem cumMatrix_det (k : ℕ) : (cumMatrix k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [cumMatrix]
  · intro i j hij
    change i < j at hij
    simp [cumMatrix, not_le.mpr hij]

private theorem cumMatrix_apply {k : ℕ} (x : Fin k → ℝ) :
    Matrix.toLin' (cumMatrix k) x = cumulative x := by
  ext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cumMatrix, cumulative,
    Finset.sum_filter, ite_mul]

private theorem partial_volume (k : ℕ) :
    MeasurePreserving (cumulative : (Fin k → ℝ) → Fin k → ℝ) volume volume := by
  have he : (cumulative : (Fin k → ℝ) → Fin k → ℝ) = Matrix.toLin' (cumMatrix k) :=
    funext fun x => (cumMatrix_apply x).symm
  rw [he]
  refine ⟨(Matrix.toLin' (cumMatrix k)).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [cumMatrix_det]; exact one_ne_zero),
    cumMatrix_det]
  simp

private theorem density_measurable : Measurable (exponentialPDF 1) :=
  ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)

private theorem exp_density : E = volume.withDensity (exponentialPDF 1) := rfl

private theorem exp_tail {x : ℝ} (hx : 0 ≤ x) :
    E (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  have ha : E (Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
    rw [exp_density, withDensity_apply _ measurableSet_Iic,
      lintegral_exponentialPDF_eq_antiDeriv one_pos, if_pos hx, one_mul]
  have hb : E (Iic x) + E (Ioi x) = 1 := by
    simpa [compl_Iic] using measure_add_measure_compl (μ := E) measurableSet_Iic
  have hc : ENNReal.ofReal (1 - Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
      (Real.exp_pos _).le]
    simp
  rw [ha] at hb
  exact (ENNReal.add_right_inj (by finiteness)).mp (hb.trans hc.symm)

private theorem waits_positive : ∀ᵐ x ∂W, ∀ i, 0 < x i := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ y ∂E, y ∈ Ioi (0 : ℝ) := by
    apply (ae_iff_measure_eq (μ := E) (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet).mpr
    change E (Ioi 0) = E univ
    simp [exp_tail (x := 0) le_rfl]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => E) i).quasiMeasurePreserving.ae h

private theorem exp_density_real (x : ℝ) :
    (exponentialPDF 1 x).toReal = (Ici (0 : ℝ)).indicator (fun y => Real.exp (-y)) x := by
  by_cases hx : 0 ≤ x
  · simp [Set.indicator_of_mem, hx, exponentialPDF_of_nonneg hx, Real.exp_nonneg]
  · simp [Set.indicator_of_notMem, hx, exponentialPDF_of_neg (lt_of_not_ge hx)]

private theorem exp_integrable : Integrable (fun x : ℝ => x) E := by
  rw [exp_density, integrable_withDensity_iff_integrable_smul' density_measurable]
  · have hh : (fun x : ℝ => (exponentialPDF 1 x).toReal • x) =
        (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) * x) := by
      funext x
      rw [smul_eq_mul, exp_density_real, indicator_mul_left]
    rw [hh, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    norm_num at h
    exact h
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem exp_mean : ∫ x : ℝ, x ∂E = 1 := by
  rw [exp_density, integral_withDensity_eq_integral_toReal_smul density_measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  · have hh : (fun x : ℝ => (exponentialPDF 1 x).toReal • x) =
        (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) * x) := by
      funext x
      rw [smul_eq_mul, exp_density_real, indicator_mul_left]
    rw [hh, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
    norm_num [show Real.Gamma 2 = 1 by simp [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one]] at h
    exact h.symm

private theorem waits_law_large_numbers :
    ∀ᵐ x ∂W, Tendsto (fun n : ℕ => arrival (x, fun _ => false) n / n)
      atTop (𝓝 (1 : ℝ)) := by
  have hp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => E) i
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) W :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have he : ∫ x : ℕ → ℝ, x 0 ∂W = 1 := by
    calc
      _ = ∫ y : ℝ, y ∂(W.map (Function.eval 0)) :=
        (integral_map (hp 0).measurable.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y : ℝ, y ∂E := congrArg (fun m => ∫ y : ℝ, y ∂m) (hp 0).map_eq
      _ = 1 := exp_mean
  have hs := strong_law_ae_real _ ((hp 0).integrable_comp_of_integrable exp_integrable)
    (fun _ _ hij => hi.indepFun hij)
    (fun i => ⟨(hp i).measurable.aemeasurable, (hp 0).measurable.aemeasurable,
      (hp i).map_eq.trans (hp 0).map_eq.symm⟩)
  simp only [Function.eval, he] at hs
  exact hs

private theorem waits_linear :
    ∀ᵐ x ∂W, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 ≤ arrival (x, fun _ => false) n ∧
      arrival (x, fun _ => false) n ≤ 2 * n := by
  filter_upwards [waits_law_large_numbers] with x hx
  filter_upwards [hx.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hx.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)), eventually_gt_atTop 0]
    with n hlo hhi hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact ⟨by linarith [(lt_div_iff₀ hn').mp hlo], by linarith [(div_lt_iff₀ hn').mp hhi]⟩

private theorem split_last (k : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ => (x k, takeFin k x)) W
      (E.prod (Measure.pi fun _ : Fin k => E)) := by
  convert (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => E) (Fin.last k)).comp
    (prefix_law E (k+1)) using 1
  funext x
  ext
  · rfl
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init, takeFin]

private theorem prefix_density (k : ℕ) :
    (Measure.pi fun _ : Fin k => E) =
      (volume : Measure (Fin k → ℝ)).withDensity
        (fun x => ∏ i : Fin k, exponentialPDF 1 (x i)) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    change (Measure.pi fun _ : Fin 0 => E) = volume.withDensity 1
    rw [withDensity_one, show (fun _ : Fin 0 => E) = (fun _ : Fin 0 => (volume : Measure ℝ))
      from funext Fin.elim0]
    rfl
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
    have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => E) (Fin.last k)
    have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
    have hm : Measurable (fun x : Fin k → ℝ => ∏ i : Fin k, exponentialPDF 1 (x i)) :=
      Finset.measurable_prod _ fun i _ => density_measurable.comp (measurable_pi_apply i)
    apply e.map_measurableEquiv_injective
    change Measure.map e _ = Measure.map e _
    rw [h₁.map_eq, ih, exp_density, prod_withDensity density_measurable hm]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply e.measurable hs,
      withDensity_apply _ (e.measurable hs), ← lintegral_indicator hs,
      ← lintegral_indicator (e.measurable hs)]
    change (∫⁻ a, s.indicator _ a ∂(volume : Measure (ℝ × (Fin k → ℝ)))) = _
    rw [h₂.lintegral_map_equiv _ e]
    apply lintegral_congr
    intro x
    by_cases hx : e x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ e ⁻¹' s from hx)]
      exact (Fin.prod_univ_succAbove (fun i => exponentialPDF 1 (x i)) (Fin.last k)).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ e ⁻¹' s from hx)]

private def legalRegion (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) {k : ℕ}
    (b : Fin k → Bool) : Set (Fin k → ℝ) :=
  {a | a ∈ orderedArrivals k t ∧ lower 0 < (z : ℝ) ∧ (z : ℝ) < upper 0 ∧
    ∀ i, lower (a i) < (wordSite z b i : ℝ) ∧ (wordSite z b i : ℝ) < upper (a i)}

private theorem measurable_ordered (k : ℕ) (t : ℝ) :
    MeasurableSet (orderedArrivals k t) := by
  have he : orderedArrivals k t = (⋂ i : Fin k, ⋂ j : Fin k,
      ⋂ (_ : i < j), {a : Fin k → ℝ | a i < a j}) ∩
      (⋂ i : Fin k, (fun a : Fin k → ℝ => a i) ⁻¹' Ioc 0 t) := by
    ext a
    simp [orderedArrivals, StrictMono, Set.mem_Ioc]
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i)
      (measurable_pi_apply j)).inter
        (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc)

private theorem measurable_legal {lower upper : ℝ → ℝ} (hl : Measurable lower)
    (hu : Measurable upper) (z : ℤ) (t : ℝ) {k : ℕ} (b : Fin k → Bool) :
    MeasurableSet (legalRegion lower upper z t b) := by
  have he : legalRegion lower upper z t b = orderedArrivals k t ∩
      ({_a : Fin k → ℝ | lower 0 < (z : ℝ) ∧ (z : ℝ) < upper 0} ∩
      ⋂ i : Fin k, {a : Fin k → ℝ | lower (a i) < (wordSite z b i : ℝ)} ∩
        {a : Fin k → ℝ | (wordSite z b i : ℝ) < upper (a i)}) := by
    ext a
    simp only [legalRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [he]
  exact (measurable_ordered k t).inter ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun i => (measurableSet_lt (hl.comp (measurable_pi_apply i))
      measurable_const).inter (measurableSet_lt measurable_const (hu.comp (measurable_pi_apply i)))))

private theorem cumulative_ordered_iff {k : ℕ} (x : Fin k → ℝ) :
    (StrictMono (cumulative x) ∧ ∀ i, 0 < cumulative x i) ↔ ∀ i, 0 < x i := by
  let y : ℕ → ℝ := fun n => if h : n < k then x ⟨n,h⟩ else 0
  have hy (i : Fin k) : cumulative x i = ∑ n ∈ Finset.range (i.val + 1), y n := by
    exact (congrArg (fun f => cumulative f i) (show x = takeFin k y by
      funext j; simp [takeFin, y, j.isLt])).trans (fin_prefix_sum i y)
  constructor
  · rintro ⟨hm, hp⟩ i
    have hh := hy i
    rw [Finset.sum_range_succ, show y i.val = x i by simp [y, i.isLt]] at hh
    by_cases hi : i.val = 0
    · simpa [hi, hh] using hp i
    · let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hji : j < i := by change i.val - 1 < i.val; omega
      have hjs : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
      have hj := hy j
      rw [hjs] at hj
      linarith [hm hji]
  · intro hp
    have hn (n : ℕ) : 0 ≤ y n := by
      by_cases h : n < k <;> simp [y, h, (hp _).le]
    have hs : Monotone (fun l : ℕ => ∑ n ∈ Finset.range l, y n) :=
      monotone_nat_of_le_succ (fun n => by rw [Finset.sum_range_succ]; linarith [hn n])
    have hpos (i : Fin k) : (∑ n ∈ Finset.range i.val, y n) < cumulative x i := by
      rw [hy, Finset.sum_range_succ, show y i.val = x i by simp [y, i.isLt]]
      linarith [hp i]
    exact ⟨fun i j hij => (by
      rw [hy]
      exact (hs (show i.val + 1 ≤ j.val from hij)).trans_lt (hpos j)),
      fun i => (Finset.sum_nonneg fun n _ => hn n).trans_lt (hpos i)⟩

private theorem sum_takeFin {X : Type*} [AddCommMonoid X] (k : ℕ) (x : ℕ → X) :
    ∑ i : Fin k, takeFin k x i = ∑ n ∈ Finset.range k, x n := by
  exact Fin.sum_univ_eq_sum_range x k

private def wordEvent (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) {k : ℕ}
    (b : Fin k → Bool) : Set Trajectory :=
  {ω | cumulative (takeFin k ω.1) ∈ legalRegion lower upper z t b ∧
    t < arrival ω (k+1) ∧ takeFin k ω.2 = b}

private instance : IsProbabilityMeasure walkLaw := by
  unfold walkLaw
  infer_instance

/- At fixed arrival times, the exponential density of the waiting times and the tail
probability for the next jump multiply to \(e^{-t}\). -/
private theorem word_event_measure {lower upper : ℝ → ℝ} (hl : Measurable lower)
    (hu : Measurable upper) (z : ℤ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (b : Fin k → Bool) :
    walkLaw (wordEvent lower upper z t b) =
      ENNReal.ofReal (Real.exp (-t)) * (2 : ℝ≥0∞)⁻¹ ^ k * volume (legalRegion lower upper z t b) := by
  let L := legalRegion lower upper z t b
  let H : Set (ℝ × (Fin k → ℝ)) :=
    {p | cumulative p.2 ∈ L ∧ t < (∑ i : Fin k, p.2 i) + p.1}
  have hL : MeasurableSet L := measurable_legal hl hu z t b
  have hH : MeasurableSet H := ((partial_volume k).measurable.comp measurable_snd hL).inter
    (measurableSet_lt (measurable_const (a := t)) (show Measurable
      (fun p : ℝ × (Fin k → ℝ) => (∑ i : Fin k, p.2 i) + p.1) by fun_prop))
  have he : wordEvent lower upper z t b =
      Prod.map (fun x : ℕ → ℝ => (x k, takeFin k x)) (takeFin k) ⁻¹' (H ×ˢ {b}) := by
    ext ω
    simp [wordEvent, H, L, arrival, Finset.sum_range_succ, sum_takeFin, and_assoc]
  have hmap := Measure.map_prod_map W B (split_last k).measurable (prefix_law stepLaw k).measurable
  rw [he, walkLaw, ← Measure.map_apply ((split_last k).measurable.prodMap
    (prefix_law stepLaw k).measurable) (hH.prod (measurableSet_singleton b)),
    ← hmap, (split_last k).map_eq, (prefix_law stepLaw k).map_eq, Measure.prod_prod,
    Measure.pi_singleton, show (∏ i : Fin k, stepLaw {b i}) = (2 : ℝ≥0∞)⁻¹ ^ k by
      simp [step_singleton]]
  suffices hh : (E.prod (Measure.pi fun _ : Fin k => E)) H =
      ENNReal.ofReal (Real.exp (-t)) * volume L by
    rw [hh]
    ac_rfl
  have hm : Measurable (fun x : Fin k → ℝ => ∏ i : Fin k, exponentialPDF 1 (x i)) :=
    Finset.measurable_prod _ fun i _ => density_measurable.comp (measurable_pi_apply i)
  rw [Measure.prod_apply_symm hH, prefix_density, lintegral_withDensity_eq_lintegral_mul _ hm
    (measurable_measure_prodMk_right hH)]
  · have hh (x : Fin k → ℝ) :
        (∏ i, exponentialPDF 1 (x i)) * E ((fun u : ℝ => (u,x)) ⁻¹' H) =
        (L.indicator (fun _ => ENNReal.ofReal (Real.exp (-t)))) (cumulative x) := by
      by_cases hx : cumulative x ∈ L
      · have ho := hx.1
        have hpos := (cumulative_ordered_iff x).mp ⟨ho.1, fun i => (ho.2 i).1⟩
        have hs : ∑ i : Fin k, x i ≤ t := by
          cases k with
          | zero => simpa using ht
          | succ k =>
            have hh := (ho.2 (Fin.last k)).2
            simpa [cumulative, Fin.le_last] using hh
        have hsec : (fun u : ℝ => (u,x)) ⁻¹' H = Ioi (t - ∑ i : Fin k, x i) := by
          ext u
          change (cumulative x ∈ L ∧ t < (∑ i : Fin k, x i) + u) ↔ _
          rw [mem_Ioi, and_iff_right hx]
          constructor <;> intro hh <;> linarith
        rw [hsec, exp_tail (sub_nonneg.mpr hs), indicator_of_mem hx]
        simp_rw [exponentialPDF_of_nonneg (hpos _).le, one_mul]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
          ← Real.exp_sum, Finset.sum_neg_distrib, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add]
        congr 2
        ring
      · have hsec : (fun u : ℝ => (u,x)) ⁻¹' H = ∅ := by
          ext u
          simp [H, hx]
        simp [hsec, indicator_of_notMem hx]
    simp_rw [Pi.mul_apply, hh]
    rw [(partial_volume k).lintegral_comp (measurable_const.indicator hL),
      lintegral_indicator hL, lintegral_const, Measure.restrict_apply_univ]

private theorem word_event_measurable {lower upper : ℝ → ℝ} (hl : Measurable lower)
    (hu : Measurable upper) (z : ℤ) (t : ℝ) {k : ℕ} (b : Fin k → Bool) :
    MeasurableSet (wordEvent lower upper z t b) := by
  refine (((partial_volume k).measurable.comp ((prefix_law E k).measurable.comp
    measurable_fst)) (measurable_legal hl hu z t b)).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_lt (measurable_const (a := t))
      (show Measurable (fun ω : Trajectory => arrival ω (k+1)) by unfold arrival; fun_prop)
  · exact ((prefix_law stepLaw k).measurable.comp measurable_snd) (measurableSet_singleton b)

private theorem legal_finite {lower upper : ℝ → ℝ} {z : ℤ} {t : ℝ} {k : ℕ}
    (b : Fin k → Bool) : volume (legalRegion lower upper z t b) ≠ ∞ := by
  have hs : legalRegion lower upper z t b ⊆ univ.pi (fun _ => Icc 0 t) := by
    intro a ha
    exact mem_univ_pi.mpr fun i => ⟨(ha.1.2 i).1.le, (ha.1.2 i).2⟩
  apply ne_top_of_le_ne_top _ (measure_mono hs)
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

private theorem integral_legal {lower upper : ℝ → ℝ} (hl : Measurable lower)
    (hu : Measurable upper) (z : ℤ) (t : ℝ) (k : ℕ) :
    (∫ a in orderedArrivals k t, (legalCount lower upper z a : ℝ)) =
      ∑ b : Fin k → Bool, (volume (legalRegion lower upper z t b)).toReal := by
  classical
  rw [← integral_indicator (measurable_ordered k t)]
  have he (a : Fin k → ℝ) :
      (orderedArrivals k t).indicator (fun a => (legalCount lower upper z a : ℝ)) a =
      ∑ b : Fin k → Bool, (legalRegion lower upper z t b).indicator (fun _ => (1 : ℝ)) a := by
    by_cases ha : a ∈ orderedArrivals k t
    · rw [indicator_of_mem ha, legalCount, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      simp [Set.indicator, legalRegion, ha]
    · rw [indicator_of_notMem ha]
      simp [Set.indicator, legalRegion, ha]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [integral_indicator (measurable_legal hl hu z t b), setIntegral_const]
    simp [measureReal_def]
  · intro b _
    rw [integrable_indicator_iff (measurable_legal hl hu z t b)]
    exact integrableOn_const (legal_finite b)

private def positiveWaits : Set Trajectory := {ω | ∀ i, 0 < ω.1 i}

private theorem measurable_positiveWaits : MeasurableSet positiveWaits := by
  rw [show positiveWaits = (⋂ i : ℕ, {ω : Trajectory | 0 < ω.1 i}) by ext; simp [positiveWaits]]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)

private theorem ae_positiveWaits : ∀ᵐ ω ∂walkLaw, ω ∈ positiveWaits :=
  Measure.quasiMeasurePreserving_fst.ae waits_positive

private theorem arrival_strict {ω : Trajectory} (hω : ω ∈ positiveWaits) :
    StrictMono (arrival ω) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [arrival, arrival, Finset.sum_range_succ]
    linarith [show 0 < ω.1 i from hω i]

private theorem ae_arrival_unbounded : ∀ᵐ ω ∂walkLaw, Tendsto (arrival ω) atTop atTop := by
  have h : ∀ᵐ x ∂W, Tendsto (arrival (x, fun _ => false)) atTop atTop := by
    filter_upwards [waits_linear] with x hx
    refine tendsto_atTop_mono' _ (hx.mono fun n hn => hn.1) ?_
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  exact Measure.quasiMeasurePreserving_fst.ae h

private theorem word_event_iff {lower upper : ℝ → ℝ} {z : ℤ} {t : ℝ} (ht : 0 ≤ t)
    {ω : Trajectory} (hω : ω ∈ positiveWaits) {k : ℕ} (b : Fin k → Bool) :
    ω ∈ wordEvent lower upper z t b ↔
      Survives lower upper z t ω ∧ arrival ω k ≤ t ∧ t < arrival ω (k+1) ∧ takeFin k ω.2 = b := by
  have hmon := arrival_strict hω
  have h0 : arrival ω 0 = 0 := by simp [arrival]
  have h1 : site z ω 0 = z := by simp [site]
  have hp (i : Fin k) : cumulative (takeFin k ω.1) i = arrival ω (i.val+1) :=
    partial_prefix ω.1 i
  have hb (i : Fin k) : wordSite z (takeFin k ω.2) i = site z ω (i.val+1) :=
    word_prefix z ω.2 i
  constructor
  · intro hw
    rcases hw with ⟨⟨ho, hz₁, hz₂, hleg⟩, hcross, hword⟩
    have htk : arrival ω k ≤ t := by
      cases k with
      | zero => rwa [h0]
      | succ k => simpa [hp] using (ho.2 (Fin.last k)).2
    refine ⟨?_, htk, hcross, hword⟩
    intro n hn
    cases n with
    | zero => simpa only [h0, h1] using And.intro hz₁ hz₂
    | succ n =>
      have hi : n < k := by
        by_contra! hnk
        exact (not_lt_of_ge hn) (hcross.trans_le (hmon.monotone (by omega)))
      have hh := hleg ⟨n, hi⟩
      rw [← hword, hb, hp] at hh
      exact hh
  · rintro ⟨hs, htk, hcross, rfl⟩
    have hleg₀ := hs 0 (h0.symm ▸ ht)
    rw [h0, h1] at hleg₀
    have htk' (i : Fin k) : arrival ω (i.val+1) ≤ t :=
      (hmon.monotone i.isLt).trans htk
    refine ⟨⟨⟨?_, ?_⟩, hleg₀.1, hleg₀.2, ?_⟩, hcross, rfl⟩
    · intro i j hij
      rw [hp, hp]
      exact hmon (Nat.succ_lt_succ hij)
    · intro i
      rw [hp, ← h0]
      exact ⟨hmon (Nat.zero_lt_succ _), htk' i⟩
    · intro i
      rw [hp, hb]
      exact hs _ (htk' i)

/- The last jump before the horizon partitions survival into the events indexed by legal words. -/
private theorem finite_time (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ)
    (hl : Antitone lower) (hu : Monotone upper) (ht : 0 ≤ t) :
    (walkLaw {ω | Survives lower upper z t ω}).toReal =
      Real.exp (-t) * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k *
        ∫ a in orderedArrivals k t, (legalCount lower upper z a : ℝ) := by
  classical
  let G (k : ℕ) (b : Fin k → Bool) := wordEvent lower upper z t b ∩ positiveWaits
  have hG (k : ℕ) (b : Fin k → Bool) : MeasurableSet (G k b) :=
    (word_event_measurable hl.measurable hu.measurable z t b).inter measurable_positiveWaits
  have hGmeasure (k : ℕ) (b : Fin k → Bool) :
      walkLaw (G k b) = walkLaw (wordEvent lower upper z t b) := by
    apply measure_congr
    filter_upwards [ae_positiveWaits] with ω hω
    apply propext
    change (ω ∈ wordEvent lower upper z t b ∧ ω ∈ positiveWaits) ↔ _
    exact and_iff_left hω
  have hdisjN : Pairwise (Disjoint on fun k => ⋃ b, G k b) := by
    intro k l hkl
    simp only [Function.onFun, Set.disjoint_left]
    intro ω hk hℓ
    rcases mem_iUnion.mp hk with ⟨b, hb, hp⟩
    rcases mem_iUnion.mp hℓ with ⟨d, hd, _⟩
    have hk' := (word_event_iff ht hp b).mp hb
    have hl' := (word_event_iff ht hp d).mp hd
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (hk'.2.2.1.not_ge ((arrival_strict hp).monotone h |>.trans hl'.2.1))
    · exact (hl'.2.2.1.not_ge ((arrival_strict hp).monotone h |>.trans hk'.2.1))
  have hdisjB (k : ℕ) : Pairwise (Disjoint on G k) := by
    intro b d hbd
    simp only [Function.onFun, Set.disjoint_left]
    intro ω hb hd
    exact hbd (hb.1.2.2.symm.trans hd.1.2.2)
  have he : {ω | Survives lower upper z t ω} =ᵐ[walkLaw] ⋃ k, ⋃ b, G k b := by
    filter_upwards [ae_positiveWaits, ae_arrival_unbounded] with ω hp hω
    apply propext
    change Survives lower upper z t ω ↔ ω ∈ ⋃ k, ⋃ b, G k b
    simp only [Set.mem_iUnion, G, Set.mem_inter_iff]
    constructor
    · intro hs
      have hex : ∃ n, t < arrival ω n :=
        (eventually_atTop.mp (hω.eventually (eventually_gt_atTop t))).imp fun n hn => hn n le_rfl
      have hfind := Nat.find_spec hex
      cases hN : Nat.find hex with
      | zero => rw [hN] at hfind; exact False.elim (ht.not_gt (by simpa [arrival] using hfind))
      | succ n =>
        have hn : arrival ω n ≤ t := le_of_not_gt (Nat.find_min hex (by omega))
        refine ⟨n, takeFin n ω.2, (word_event_iff ht hp _).mpr ⟨hs, hn, ?_, rfl⟩, hp⟩
        simpa [hN] using hfind
    · rintro ⟨k, b, hb, _⟩
      exact ((word_event_iff ht hp b).mp hb).1
  have htotal : walkLaw {ω | Survives lower upper z t ω} =
      ∑' k : ℕ, walkLaw (⋃ b, G k b) := by
    rw [measure_congr he, measure_iUnion hdisjN (fun k => MeasurableSet.iUnion (hG k))]
  rw [htotal, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [measure_iUnion (hdisjB k) (hG k), tsum_fintype, ENNReal.toReal_sum
    (fun _ _ => measure_ne_top _ _), integral_legal hl.measurable hu.measurable, ← mul_assoc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hGmeasure, word_event_measure hl.measurable hu.measurable z ht,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  norm_num

private def increment (b : Bool) : ℝ := if b then 1 else -1

private def increments (i : ℕ) (b : ℕ → Bool) : ℝ := increment (b i)

private def displacement (b : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, increments i b

private theorem displacement_eq (ω : Trajectory) (n : ℕ) :
    (site 0 ω n : ℝ) = displacement ω.2 n := by
  simp [site, displacement, increments, increment, Int.cast_sum, apply_ite]

private theorem measurable_increment : Measurable increment := Measurable.of_discrete

private theorem measurable_displacement (n : ℕ) : Measurable (fun b => displacement b n) :=
  Finset.measurable_sum _ fun i _ => measurable_increment.comp (measurable_pi_apply i)

private theorem increments_independent : iIndepFun increments B :=
  iIndepFun_infinitePi (fun _ => measurable_increment)

private theorem increments_identical (i : ℕ) : IdentDistrib (increments i) (increments 0) B B := by
  have hp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) i
  exact (⟨(hp i).measurable.aemeasurable, (hp 0).measurable.aemeasurable,
    (hp i).map_eq.trans (hp 0).map_eq.symm⟩ :
    IdentDistrib (Function.eval i) (Function.eval 0) B B).comp measurable_increment

private theorem increments_mean (i : ℕ) : (∫ b, increments i b ∂B) = 0 := by
  have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) i
  calc
    _ = ∫ b, increment b ∂stepLaw := by
      change ∫ b, increment ((Function.eval i) b) ∂B = _
      rw [← integral_map hp.measurable.aemeasurable measurable_increment.aestronglyMeasurable,
        hp.map_eq]
    _ = 0 := by
      unfold stepLaw
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [increment]
      · exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
      · exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

private theorem increments_square_mean : (∫ b, (increments 0 b)^2 ∂B) = 1 := by
  have h (b : ℕ → Bool) : (increments 0 b)^2 = 1 := by
    cases hb : b 0 <;> simp [increments, increment, hb]
  simp [h]

private theorem increments_subgaussian (i : ℕ) : HasSubgaussianMGF (increments i) 1 B := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := B) (X := increments i) (a := -1) (b := 1)
    ((measurable_increment.comp (measurable_pi_apply i)).aemeasurable)
    (ae_of_all _ fun b => by cases hb : b i <;> norm_num [increments, increment, hb])
  rw [increments_mean, show ((‖(1 : ℝ) - -1‖₊ / 2) ^ (2 : ℕ)) = 1 by
    ext; norm_num [Real.norm_eq_abs]] at h
  convert h using 1
  funext b
  simp

private theorem summable_exp_power {p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    Summable (fun n : ℕ => Real.exp (-D * (n : ℝ)^p)) := by
  have h₀ : Summable (fun n : ℕ => (n : ℝ)^(-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply h₀.of_norm_bounded_eventually_nat
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / p) D hD).comp
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hpow : ((n : ℝ)^p)^(2 / p) = (n : ℝ)^(2 : ℝ) := by
    rw [← Real.rpow_mul hn'.le, show p * (2 / p) = 2 by field_simp]
  change ((n : ℝ)^p)^(2 / p) * Real.exp (-D * (n : ℝ)^p) < 1 at hn
  rw [hpow] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.rpow_neg hn'.le]
  rw [← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hn' _)).mpr (by nlinarith only [hn])

private theorem ae_subpower_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hi : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) 1 μ) {a d : ℝ} (ha : 1/2 < a) (hd : 0 < d) :
    ∀ᵐ b ∂μ, ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, X i b) < d * (n : ℝ)^a := by
  let G (n : ℕ) : Set Ω := {b | d * (n : ℝ)^a ≤ ∑ i ∈ Finset.range n, X i b}
  suffices hh : (∑' n, μ (G n)) ≠ ∞ by
    filter_upwards [ae_eventually_notMem hh] with b hb
    exact hb.mono fun n hn => lt_of_not_ge hn
  let f (n : ℕ) := Real.exp (-(d^2 / 2) * (n : ℝ)^(2*a-1))
  have hs : Summable f := summable_exp_power (by linarith) (by positivity)
  have he (n : ℕ) (hn : 0 < n) :
      -(d * (n : ℝ)^a)^2 / (2 * n * (((1 : NNReal) : ℝ))) =
        -(d^2 / 2) * (n : ℝ)^(2*a-1) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [NNReal.coe_one, mul_one, mul_pow, ← Real.rpow_mul_natCast hn'.le,
      Nat.cast_ofNat, Real.rpow_sub hn', Real.rpow_one]
    ring_nf
  intro htop
  have htop' := ENNReal.tsum_add_one_eq_top htop (measure_ne_top μ (G 0))
  apply (show (∑' n, μ (G (n+1))) ≠ ∞ from ?_) htop'
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (f (n+1))) ?_)
  · exact (hs.comp_injective Nat.succ_injective).tsum_ofReal_ne_top
  · intro n
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n+1)
      hi (fun i _ => hX i) (show 0 ≤ d * ((n+1 : ℕ) : ℝ)^a by positivity)
    rw [he _ (Nat.succ_pos n)] at h
    simpa [G, f, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (G (n+1)))] using
      ENNReal.ofReal_le_ofReal h

/- The two Hoeffding bounds are summable for every power strictly larger than one half. -/
private theorem signs_subpower {a d : ℝ} (ha : 1/2 < a) (hd : 0 < d) :
    ∀ᵐ b ∂B, ∀ᶠ n in atTop, |displacement b n| < d * (n : ℝ)^a := by
  have hin : iIndepFun (fun i => -(increments i)) B :=
    increments_independent.comp _ (fun _ => measurable_neg)
  filter_upwards [ae_subpower_upper increments_independent increments_subgaussian ha hd,
    ae_subpower_upper hin (fun i => (increments_subgaussian i).neg) ha hd] with b hp hm
  filter_upwards [hp, hm] with n hn hn'
  rw [abs_lt]
  change (∑ i ∈ Finset.range n, -(increments i b)) < _ at hn'
  rw [Finset.sum_neg_distrib] at hn'
  exact ⟨neg_lt.mp hn', hn⟩

private theorem blocks_law {I : Type*} {J : I → Type*} {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (index : (Σ i, J i) → ℕ) (hinj : Injective index) :
    MeasurePreserving (fun x : ℕ → X => fun i j => x (index ⟨i,j⟩))
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.infinitePi fun i : I => Measure.infinitePi fun _ : J i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => X)
  have he : (fun x : ℕ → X => fun i j => x (index ⟨i,j⟩)) =
      e ∘ (fun (x : ℕ → X) p => x (index p)) := rfl
  rw [he]
  have h₁ : MeasurePreserving (fun (x : ℕ → X) p => x (index p))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi fun _ : (Σ i, J i) => μ) :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj hinj⟩
  have h₂ : MeasurePreserving e (Measure.infinitePi fun _ : (Σ i, J i) => μ)
      (Measure.infinitePi fun i : I => Measure.infinitePi fun _ : J i => μ) :=
    ⟨e.measurable, Measure.infinitePi_map_piCurry (fun _ _ => μ)⟩
  exact h₂.comp h₁

private noncomputable def normalized (n : ℕ) (b : ℕ → Bool) : ℝ :=
  (Real.sqrt n)⁻¹ * displacement b n

private theorem measurable_normalized (n : ℕ) : Measurable (normalized n) :=
  (measurable_displacement n).const_mul _

private theorem normal_tail_limit (K : ℝ) :
    Tendsto (fun n => B (normalized n ⁻¹' Ioi K)) atTop (𝓝 (gaussianReal 0 1 (Ioi K))) := by
  have hid : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ht := tendstoInDistribution_inv_sqrt_mul_sum (X := increments) hid
    (increments_mean 0) increments_square_mean increments_independent increments_identical
  have hg : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hnull : gaussianReal 0 1 (frontier (Ioi K)) = 0 := by simp
  have h₀ : (Measure.map id (gaussianReal 0 1)) (frontier (Ioi K)) = 0 := by
    rw [Measure.map_id]
    exact hnull
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto h₀
  change Tendsto (fun n => Measure.map (normalized n) B (Ioi K)) atTop
    (𝓝 (Measure.map id (gaussianReal 0 1) (Ioi K))) at h
  simp_rw [Measure.map_apply (measurable_normalized _) measurableSet_Ioi, Measure.map_id] at h
  exact h

private def blockIndex (p : Σ j : ℕ, Fin (2^j)) : ℕ := 2^p.1 + p.2.val

private theorem blockIndex_injective : Injective blockIndex := by
  rintro ⟨j,i⟩ ⟨l,k⟩ h
  change 2^j + i.val = 2^l + k.val at h
  have hjl : j = l := by
    rcases lt_trichotomy j l with h₁ | h₁ | h₁
    · have h₂ : (2 : ℕ)^(j+1) ≤ 2^l := Nat.pow_le_pow_right (by decide) h₁
      rw [pow_succ] at h₂
      have := i.isLt
      omega
    · exact h₁
    · have h₂ : (2 : ℕ)^(l+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h₁
      rw [pow_succ] at h₂
      have := k.isLt
      omega
  subst l
  congr
  exact Fin.ext (by omega)

private noncomputable def blockFunctional (j : ℕ) (u : Fin (2^j) → Bool) : ℝ :=
  (Real.sqrt ((2^j : ℕ) : ℝ))⁻¹ * ∑ i, increment (u i)

private noncomputable def blockNormalized (j : ℕ) (b : ℕ → Bool) : ℝ :=
  blockFunctional j (fun i => b (2^j + i.val))

private theorem blockFunctional_measurable (j : ℕ) : Measurable (blockFunctional j) := by
  unfold blockFunctional
  exact (Finset.measurable_sum _ fun i _ => measurable_increment.comp
    (measurable_pi_apply i)).const_mul _

private theorem blockNormalized_measurable (j : ℕ) : Measurable (blockNormalized j) :=
  (blockFunctional_measurable j).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

private theorem blockNormalized_independent : iIndepFun blockNormalized B := by
  let Q : Measure ((j : ℕ) → Fin (2^j) → Bool) :=
    Measure.infinitePi fun j : ℕ => Measure.infinitePi fun _ : Fin (2^j) => stepLaw
  let F (b : ℕ → Bool) (j : ℕ) (i : Fin (2^j)) := b (blockIndex ⟨j,i⟩)
  have hp : MeasurePreserving F B Q := blocks_law stepLaw blockIndex blockIndex_injective
  have hi : iIndepFun (fun j (x : (j : ℕ) → Fin (2^j) → Bool) => blockFunctional j (x j)) Q :=
    iIndepFun_infinitePi blockFunctional_measurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  have hm (j : ℕ) (hj : j ∈ s) :
      MeasurableSet ((fun x : (j : ℕ) → Fin (2^j) → Bool => blockFunctional j (x j)) ⁻¹' A j) :=
    ((blockFunctional_measurable j).comp (measurable_pi_apply j)) (hA j hj)
  have h := hi.measure_inter_preimage_eq_mul s hA
  rw [← hp.map_eq] at h
  rw [Measure.map_apply hp.measurable (s.measurableSet_biInter hm)] at h
  rw [preimage_iInter₂] at h
  have hpre (j : ℕ) : F ⁻¹' ((fun x => blockFunctional j (x j)) ⁻¹' A j) =
      blockNormalized j ⁻¹' A j := rfl
  simp_rw [hpre] at h
  refine h.trans ?_
  apply Finset.prod_congr rfl
  intro j hj
  rw [Measure.map_apply hp.measurable (hm j hj), hpre]

private theorem block_tail_law (j : ℕ) (K : ℝ) :
    B (blockNormalized j ⁻¹' Ioi K) = B (normalized (2^j) ⁻¹' Ioi K) := by
  let shift (b : ℕ → Bool) (i : ℕ) := b (2^j + i)
  have hmap : MeasurePreserving shift B B :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun i => 2^j + i) (by intro a b h; exact Nat.add_left_cancel h)⟩
  have hh : shift ⁻¹' (normalized (2^j) ⁻¹' Ioi K) =
      blockNormalized j ⁻¹' Ioi K := by
    ext b
    simp only [Set.mem_preimage, blockNormalized, blockFunctional, normalized, displacement, increments, shift]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => increment (b (2^j + i)))]
  calc
    _ = B (shift ⁻¹' (normalized (2^j) ⁻¹' Ioi K)) := by rw [hh]
    _ = _ := hmap.measure_preimage (measurable_normalized _ measurableSet_Ioi).nullMeasurableSet

/- Disjoint dyadic blocks are independent, and the central limit theorem bounds their upper
tail probabilities away from zero. -/
private theorem blocks_large (K : ℝ) :
    ∀ᵐ b ∂B, ∃ᶠ j in atTop, K < blockNormalized j b := by
  let H (j : ℕ) := blockNormalized j ⁻¹' Ioi K
  have hH (j : ℕ) : MeasurableSet (H j) := blockNormalized_measurable j measurableSet_Ioi
  have hi : iIndepSet H B :=
    (iIndepSet_iff_meas_biInter hH).mpr fun s =>
      blockNormalized_independent.measure_inter_preimage_eq_mul s
        (fun _ _ => measurableSet_Ioi)
  have hpos : 0 < gaussianReal 0 1 (Ioi K) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have he := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    simp [Real.volume_Ioi] at he
  have ht := (normal_tail_limit K).comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide))
  have hlow : ∀ᶠ j : ℕ in atTop, (gaussianReal 0 1 (Ioi K))/2 ≤ B (H j) := by
    have hh : gaussianReal 0 1 (Ioi K) / 2 < gaussianReal 0 1 (Ioi K) :=
      ENNReal.half_lt_self hpos.ne' (measure_ne_top _ _)
    filter_upwards [ht.eventually (Ioi_mem_nhds hh)] with j hj
    exact (le_of_lt (show _ < B (normalized (2^j) ⁻¹' Ioi K) from hj)).trans_eq
      (block_tail_law j K).symm
  have hsum : (∑' j, B (H j)) = ∞ := by
    by_contra hn
    have he := ENNReal.finite_const_le_of_tsum_ne_top hn
      (show gaussianReal 0 1 (Ioi K) / 2 ≠ 0 from (ENNReal.div_pos hpos.ne' (by norm_num)).ne')
    obtain ⟨N, hN⟩ := he.bddAbove
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hlow
    have hh : max J (N+1) ∈ {j | gaussianReal 0 1 (Ioi K) / 2 ≤ B (H j)} :=
      hJ _ (le_max_left _ _)
    have := hN hh
    omega
  have he := measure_limsup_eq_one hH hi hsum
  have hm : MeasurableSet (limsup H atTop) := MeasurableSet.measurableSet_limsup hH
  have ha : ∀ᵐ b ∂B, b ∈ limsup H atTop :=
    (ae_iff_measure_eq hm.nullMeasurableSet).mpr (by
      change B (limsup H atTop) = B univ
      simpa using he)
  exact ha.mono fun b hb => (mem_limsup_iff_frequently_mem.mp hb)

private theorem signs_no_sqrt_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ᵐ b ∂B, ¬ (∀ᶠ n : ℕ in atTop, |displacement b n| ≤ C * Real.sqrt n) := by
  filter_upwards [blocks_large (3*C)] with b hb
  intro hn
  have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hbig := (ht.eventually hn).and
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually hn)
  have he : ∀ᶠ j in atTop, blockNormalized j b ≤ 3*C := by
    filter_upwards [hbig] with j hj
    have hp : (0 : ℝ) < ((2^j : ℕ) : ℝ) := by positivity
    have hs : Real.sqrt ((2^(j+1) : ℕ) : ℝ) ≤ 2 * Real.sqrt ((2^j : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ, Real.sqrt_mul (by positivity)]
      have h₂ : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.sqrt_nonneg ((2 : ℝ)^j)]
    have hdiff : ∑ i : Fin (2^j), increment (b (2^j + i.val)) =
        displacement b (2^(j+1)) - displacement b (2^j) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => increment (b (2^j + i))), pow_succ, mul_two, displacement, Finset.sum_range_add,
        displacement, add_sub_cancel_left]
      simp [increments, Nat.add_comm]
    unfold blockNormalized blockFunctional
    rw [hdiff, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 hp)]
    have hh₁ := (abs_le.mp hj.1).1
    have hh₂ := (abs_le.mp hj.2).2
    simp only [Function.comp_apply] at hh₂
    nlinarith only [hh₁, hh₂, mul_le_mul_of_nonneg_left hs hC]
  exact hb (he.mono fun _ h => not_lt_of_ge h)

private def consWait (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | n+1 => p.2 n

private theorem cons_wait_law : MeasurePreserving consWait (E.prod W) W := by
  let Q : Measure (Bool → ℕ → ℝ) := Measure.infinitePi fun _ : Bool => W
  let pair (x : Bool → ℕ → ℝ) := (x false, x true)
  have hp : MeasurePreserving pair Q (W.prod W) :=
    ⟨(measurable_pi_apply false).prodMk (measurable_pi_apply true),
      Measure.infinitePi_map_eval_prod (by decide : false ≠ true)⟩
  let ev : (ℕ → ℝ) → ℝ := Function.eval 0
  have he : MeasurePreserving ev W E := measurePreserving_eval_infinitePi _ _
  have hm : MeasurePreserving (Prod.map ev id) (W.prod W) (E.prod W) := by
    refine ⟨he.measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ he.measurable measurable_id, he.map_eq, Measure.map_id]
  have h := hm.comp hp
  have hc : Measurable consWait := measurable_pi_iff.mpr fun i => by
    cases i with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hc, ?_⟩
  rw [← h.map_eq, Measure.map_map hc h.measurable]
  let index : ℕ → Bool × ℕ
    | 0 => (false,0)
    | n+1 => (true,n)
  have hi : Injective index := by
    intro n m hnm
    cases n <;> cases m <;> simp_all [index]
  let e := MeasurableEquiv.curry Bool ℕ ℝ
  have hh : consWait ∘ (Prod.map ev id ∘ pair) =
      (fun (x : Bool × ℕ → ℝ) i => x (index i)) ∘ e.symm := by
    funext x i
    cases i <;> rfl
  rw [hh, ← Measure.map_map (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    e.symm.measurable, Measure.infinitePi_map_curry_symm (fun _ _ => E)]
  exact Measure.map_infinitePi_infinitePi_of_inj hi

private theorem arrival_cons (p : ℝ × (ℕ → ℝ)) (b : ℕ → Bool) (n : ℕ) :
    arrival (consWait p, b) (n+1) = p.1 + arrival (p.2, b) n := by
  unfold arrival
  rw [Finset.sum_range_succ']
  simp [consWait, add_comm]

private theorem displacement_abs_le (b : ℕ → Bool) (n : ℕ) :
    |displacement b n| ≤ n := by
  unfold displacement
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  have h (i : ℕ) : |increments i b| = 1 := by cases hb : b i <;> simp [increments, increment, hb]
  simp [h]

private theorem measurable_survive_forever (c a : ℝ) :
    MeasurableSet {ω | ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)} := by
  rw [show {ω | ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)} =
      ⋂ n : ℕ, {ω | |displacement ω.2 n| < radius c a (arrival ω n)} by
    ext ω
    simp [displacement_eq]]
  refine MeasurableSet.iInter fun n => measurableSet_lt
    ((measurable_displacement n).comp measurable_snd).abs ?_
  unfold radius arrival
  fun_prop

/- A long first wait makes every site in a finite prefix admissible while the linear lower
bound on the remaining arrival times controls all later jumps. -/
private theorem forever_pos {c a : ℝ} (hc : 0 < c) (ha : 1/2 < a) :
    0 < walkLaw {ω | ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)} := by
  let d := c * (1/2 : ℝ)^a
  have hd : 0 < d := by dsimp [d]; positivity
  have ha₀ : 0 < a := by linarith
  let G (N : ℕ) : Set (ℕ → Bool) :=
    {b | ∀ n ≥ N, |displacement b n| < d * (n : ℝ)^a}
  let H (N : ℕ) : Set (ℕ → ℝ) :=
    {x | (∀ i, 0 < x i) ∧ ∀ n ≥ N, (n : ℝ) / 2 ≤ arrival (x, fun _ => false) n}
  have hG : ∃ N, 0 < B (G N) := by
    by_contra! hz
    have he : ∀ᵐ b ∂B, b ∈ ⋃ N, G N := by
      filter_upwards [signs_subpower ha hd] with b hb
      exact mem_iUnion.mpr (eventually_atTop.mp hb)
    have hzero : B (⋃ N, G N) = 0 := by
      apply nonpos_iff_eq_zero.mp
      exact (measure_iUnion_le G).trans (by simp [fun N => nonpos_iff_eq_zero.mp (hz N)])
    have hn := measure_union_le (⋃ N, G N) (⋃ N, G N)ᶜ (μ := B)
    have hz' : B (⋃ N, G N)ᶜ = 0 := ae_iff.mp he
    rw [Set.union_compl_self, measure_univ, hzero, hz', add_zero] at hn
    exact not_le_of_gt one_pos hn
  have hH : ∃ N, 0 < W (H N) := by
    by_contra! hz
    have he : ∀ᵐ x ∂W, x ∈ ⋃ N, H N := by
      filter_upwards [waits_positive, waits_linear] with x hx hx'
      obtain ⟨N, hN⟩ := eventually_atTop.mp hx'
      exact mem_iUnion.mpr ⟨N, hx, fun n hn => (hN n hn).1⟩
    have hzero : W (⋃ N, H N) = 0 := by
      apply nonpos_iff_eq_zero.mp
      exact (measure_iUnion_le H).trans (by simp [fun N => nonpos_iff_eq_zero.mp (hz N)])
    have hn := measure_union_le (⋃ N, H N) (⋃ N, H N)ᶜ (μ := W)
    have hz' : W (⋃ N, H N)ᶜ = 0 := ae_iff.mp he
    rw [Set.union_compl_self, measure_univ, hzero, hz', add_zero] at hn
    exact not_le_of_gt one_pos hn
  obtain ⟨M, hM⟩ := hG
  obtain ⟨N, hN⟩ := hH
  let K := max M (N+1)
  have hlim : Tendsto (fun L : ℝ => c * (1 + L)^a) atTop atTop :=
    ((tendsto_rpow_atTop ha₀).comp (tendsto_atTop_add_const_left _ _ tendsto_id)).const_mul_atTop hc
  obtain ⟨L, hL₀, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ (K : ℝ) < c * (1+L)^a :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (eventually_gt_atTop (K : ℝ)))).exists
  let F : ((ℝ × (ℕ → ℝ)) × (ℕ → Bool)) → Trajectory := Prod.map consWait id
  have hF : MeasurePreserving F ((E.prod W).prod B) walkLaw := by
    refine ⟨cons_wait_law.measurable.prodMap measurable_id, ?_⟩
    change Measure.map (Prod.map consWait id) ((E.prod W).prod B) = _
    rw [walkLaw, ← Measure.map_prod_map _ _ cons_wait_law.measurable measurable_id,
      cons_wait_law.map_eq, Measure.map_id]
  let S : Set Trajectory := {ω | ∀ n, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)}
  have hsub : (Ioi L ×ˢ H N) ×ˢ G M ⊆ F ⁻¹' S := by
    rintro ⟨⟨u,x⟩,b⟩ ⟨⟨hu,hx⟩,hb⟩ n
    change L < u at hu
    rw [displacement_eq]
    change |displacement b n| < radius c a (arrival (consWait (u,x), b) n)
    cases n with
    | zero => simp [displacement, arrival, radius, hc]
    | succ n =>
      rw [arrival_cons, radius]
      have hsum : 0 ≤ arrival (x,b) n := Finset.sum_nonneg fun i _ => (hx.1 i).le
      by_cases hn : K ≤ n+1
      · have hnN : N ≤ n := by have := le_max_right M (N+1); omega
        have hnM : M ≤ n+1 := (le_max_left _ _).trans hn
        have hxlin : (n : ℝ)/2 ≤ arrival (x,b) n := hx.2 n hnN
        have hy : (1/2 : ℝ) * ((n+1 : ℕ) : ℝ) ≤ 1 + max (u + arrival (x,b) n) 0 := by
          push_cast
          linarith [le_max_left (u + arrival (x,b) n) 0]
        apply (hb (n+1) hnM).trans_le
        dsimp [d]
        rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hy ha₀.le) hc.le
      · apply (displacement_abs_le b (n+1)).trans_lt
        have hn' : (((n+1 : ℕ) : ℝ)) ≤ K := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
        have hh : 1 + L ≤ 1 + max (u + arrival (x,b) n) 0 := by
          linarith [le_max_left (u + arrival (x,b) n) 0]
        exact (hn'.trans_lt hL).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hh ha₀.le) hc.le)
  rw [show 0 < walkLaw S ↔ 0 < walkLaw _ from Iff.rfl,
    ← hF.measure_preimage (measurable_survive_forever c a).nullMeasurableSet]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod, Measure.prod_prod, exp_tail hL₀]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), hN⟩, hM⟩

private theorem forever_zero {c a : ℝ} (hc : 0 < c) (ha' : a ≤ 1/2) :
    walkLaw {ω | ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)} = 0 := by
  suffices hh : ∀ᵐ ω : Trajectory ∂walkLaw,
      ¬ ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n) by
    simpa only [not_not] using ae_iff.mp hh
  have hT : ∀ᵐ ω ∂walkLaw, ∀ᶠ n : ℕ in atTop, arrival ω n ≤ 2 * n :=
    Measure.quasiMeasurePreserving_fst.ae <| waits_linear.mono fun x hx =>
      hx.mono fun _ h => h.2
  have hS : ∀ᵐ ω ∂walkLaw, ¬ (∀ᶠ n : ℕ in atTop,
      |displacement ω.2 n| ≤ (3*c) * Real.sqrt n) :=
    Measure.quasiMeasurePreserving_snd.ae (signs_no_sqrt_bound (3*c) (by positivity))
  filter_upwards [hT,hS] with ω hω hn
  intro h
  apply hn
  filter_upwards [hω, eventually_ge_atTop (1 : ℕ)] with n ht hn'
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have ht' : 1 + max (arrival ω n) 0 ≤ 3 * n := by
    have hh : max (arrival ω n) 0 ≤ 2 * n := max_le ht (by linarith)
    linarith
  have hpow : (1 + max (arrival ω n) 0)^a ≤ 3 * Real.sqrt n := by
    calc
      _ ≤ (1 + max (arrival ω n) 0)^(1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by have := le_max_right (arrival ω n) 0; linarith) ha'
      _ = Real.sqrt (1 + max (arrival ω n) 0) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (9 * n) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
  have hp := h n
  rw [displacement_eq, radius] at hp
  calc
    _ ≤ c * (1 + max (arrival ω n) 0)^a := hp.le
    _ ≤ c * (3 * Real.sqrt n) := mul_le_mul_of_nonneg_left hpow hc.le
    _ = _ := by ring

private theorem forever (c a : ℝ) (hc : 0 < c) (_ha : 0 < a) :
    (0 < walkLaw {ω | ∀ n : ℕ, |(site 0 ω n : ℝ)| < radius c a (arrival ω n)} ↔
      (1/2 : ℝ) < a) := by
  constructor
  · intro h
    by_contra! h'
    exact h.ne' (forever_zero hc h')
  · exact forever_pos hc
end OMA.Mo479412

/-- The ordered-arrival formula and the sharp threshold for a symmetric power boundary. -/
theorem OMA.solution : type_of% @OMA.S_mo_479412.main :=
  ⟨OMA.Mo479412.finite_time, OMA.Mo479412.forever⟩
