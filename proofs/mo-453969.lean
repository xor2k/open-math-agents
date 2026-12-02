import OMAStatements.S_mo_453969

/-!
Matt F.'s MathOverflow comment predicts the two limits from normal tails.
For disjoint intervals of lengths proportional to `1/n` at the left endpoint,
the count vector converges to independent Poisson variables. The characteristic
function uses the exponential power limit in Michael Hardy's calculation for the
minimum. A normal approximation to large-rate Poisson variables then gives each
interval a uniformly positive chance to supply all the observations needed for
one rank. Reflection exchanges the two endpoints.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open OMA.S_mo_453969
open scoped ENNReal NNReal InnerProductSpace Asymptotics

noncomputable section

namespace UniformOrderExtrema

private abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Icc]

private instance (n : ℕ) : IsProbabilityMeasure (uniformSample n) := by
  unfold uniformSample
  infer_instance

private def law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    ProbabilityMeasure β :=
  ⟨μ.map f, Measure.isProbabilityMeasure_map hf.aemeasurable⟩

private abbrev squareRate (r : ℕ) : ℝ≥0 := (r : ℝ≥0) ^ 2

private def normalizedPoisson (r : ℕ) : ℕ → ℝ :=
  fun x ↦ (x : ℝ) / r - r

private theorem poisson_exponent_limit (c : ℂ) :
    Tendsto (fun r : ℕ ↦ (r : ℂ)^2 * (Complex.exp (c / r) - 1 - c / r))
      atTop (𝓝 (c^2 / 2)) := by
  by_cases hc : c = 0
  · simp [hc]
  have hTaylor : (fun u : ℂ ↦ Complex.exp u - (1 + u + u^2 / 2)) =o[𝓝 0]
      (fun u ↦ u^2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Complex.exp_sub_sum_range_succ_isLittleO_pow 2
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℂ)⁻¹)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun r : ℕ ↦ ((r : ℝ)⁻¹)) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hu : Tendsto (fun r : ℕ ↦ c / (r : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul c
  have h := ((hTaylor.tendsto_div_nhds_zero.comp hu).mul_const (c^2)).add_const (c^2 / 2)
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  dsimp
  field_simp [hc, hr']
  ring

private theorem poisson_normal_limit :
    Tendsto (fun r : ℕ ↦ law (poissonMeasure (squareRate r))
      (show Measurable (normalizedPoisson r) from .of_discrete))
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  have h := (poisson_exponent_limit ((t : ℂ) * Complex.I)).cexp
  have hlim : ((t : ℂ) * Complex.I)^2 / 2 = -(t : ℂ)^2 / 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hlim] at h
  change Tendsto _ atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [show charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ)^2 / 2) by
    simp [charFun_gaussianReal, neg_div]]
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  change _ = charFun ((poissonMeasure (squareRate r)).map (normalizedPoisson r)) t
  have heq : normalizedPoisson r =
      (fun x : ℝ ↦ x + -(r : ℝ)) ∘ ((r : ℝ)⁻¹ * ·) ∘ (Nat.cast : ℕ → ℝ) := by
    funext x
    simp [normalizedPoisson, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
  rw [heq, ← Measure.map_map (by fun_prop) Measurable.of_discrete,
    ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_map_mul, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply]
  push_cast
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [show (↑r : ℂ)⁻¹ * ↑t * Complex.I = (↑t * Complex.I) / ↑r by ring]
  field_simp [hr']
  ring

/-- A Poisson variable of rate `r²` exceeds `r² + D r` with uniformly positive
probability for all sufficiently large `r`. -/
private theorem poisson_tail (D : ℕ) :
    ∃ (q : ℝ≥0∞) (R : ℕ), 0 < q ∧ q < 1 ∧ ∀ r ≥ R,
      q ≤ poissonMeasure (squareRate r) {x | r^2 + D*r ≤ x} := by
  have hg : 0 < gaussianReal 0 1 (Ioi (D : ℝ)) := by
    by_contra! h
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      (nonpos_iff_eq_zero.mp h)
    exact (ne_of_gt (isOpen_Ioi.measure_pos volume ⟨(D : ℝ) + 1, by simp⟩)) hz
  obtain ⟨q, hq0, hq⟩ := exists_between hg
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    poisson_normal_limit (isOpen_Ioi (a := (D : ℝ)))
  have he := eventually_lt_of_lt_liminf (hq.trans_le hm)
    (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)
  have he' : ∀ᶠ r : ℕ in atTop, q ≤ poissonMeasure (squareRate r) {x | r^2 + D*r ≤ x} := by
    filter_upwards [he, eventually_ge_atTop 1] with r hr hpos
    change q < (poissonMeasure (squareRate r)).map (normalizedPoisson r) (Ioi (D : ℝ)) at hr
    rw [Measure.map_apply Measurable.of_discrete measurableSet_Ioi] at hr
    refine hr.le.trans (measure_mono ?_)
    intro x hx
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h : (D : ℝ) + r < (x : ℝ) / r := by
      change (D : ℝ) < (x : ℝ) / r - r at hx
      linarith
    have h' := (lt_div_iff₀ hr0).mp h
    exact_mod_cast (show (r : ℝ)^2 + (D : ℝ)*r ≤ (x : ℝ) by nlinarith)
  obtain ⟨R, hR⟩ := eventually_atTop.1 he'
  exact ⟨q, R, hq0, hq.trans_le prob_le_one, hR⟩

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def intervalCount {n : ℕ} (x : Fin n → ℝ) (s : Set ℝ) : ℕ :=
  by classical exact (Finset.univ.filter (fun j ↦ x j ∈ s)).card

private def bin {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) (i : Fin m) : Set ℝ :=
  Ioc (a i / (n : ℝ)) (b i / (n : ℝ))

private def binCounts {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) (x : Fin n → ℝ) : Vec m :=
  WithLp.toLp 2 (fun i ↦ (intervalCount x (bin a b n i) : ℝ))

private def poissonVec {m : ℕ} (x : Fin m → ℕ) : Vec m :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

private theorem cast_intervalCount {n : ℕ} (x : Fin n → ℝ) (s : Set ℝ) :
    (intervalCount x s : ℝ) = ∑ j : Fin n, s.indicator (fun _ ↦ (1 : ℝ)) (x j) := by
  classical
  simpa only [intervalCount, Set.indicator_apply] using
    (Finset.sum_boole (R := ℝ) (fun j ↦ x j ∈ s) Finset.univ).symm

private theorem measurable_cast_intervalCount (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun x : Fin n → ℝ ↦ (intervalCount x s : ℝ)) := by
  simp_rw [cast_intervalCount]
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_const.indicator hs).comp (measurable_pi_apply j)

private theorem measurable_binCounts {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) :
    Measurable (binCounts a b n) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_cast_intervalCount n measurableSet_Ioc)

private def mark {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) (u : ℝ) : Vec m :=
  WithLp.toLp 2 (fun i ↦ (bin a b n i).indicator (fun _ ↦ (1 : ℝ)) u)

private theorem measurable_mark {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) :
    Measurable (mark a b n) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_const.indicator measurableSet_Ioc)

private theorem binCounts_eq_sum {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) :
    binCounts a b n = fun x ↦ ∑ j, mark a b n (x j) := by
  funext x
  apply PiLp.ext
  intro i
  simp [binCounts, mark, WithLp.ofLp_sum, Finset.sum_apply, cast_intervalCount]

private theorem charFun_pi_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → E) (hf : ∀ i, Measurable (f i)) (t : E) :
    charFun ((Measure.pi μ).map (fun x ↦ ∑ i, f i (x i))) t =
      ∏ i, charFun ((μ i).map (f i)) t := by
  have hind := iIndepFun_pi (μ := μ) (X := f) fun i ↦ (hf i).aemeasurable
  have h := congrFun (hind.charFun_map_fun_sum_eq_prod (fun i ↦
    ((hf i).comp (measurable_pi_apply i)).aemeasurable)) t
  calc
    _ = ∏ i, charFun ((Measure.pi μ).map (f i ∘ Function.eval i)) t := by
      simpa only [Finset.prod_apply, Function.comp_def] using h
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_map (hf i) (measurable_pi_apply i), (measurePreserving_eval μ i).map_eq]

private theorem measureReal_bin {m : ℕ} {a b : Fin m → ℝ} {n : ℕ} {i : Fin m}
    (hn : 0 < (n : ℝ)) (ha : 0 ≤ a i) (hab : a i ≤ b i) (hb : b i ≤ n) :
    unitLaw.real (bin a b n i) = (b i - a i) / n := by
  have hsub : bin a b n i ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨(div_nonneg ha hn.le).trans hx.1.le, hx.2.trans ((div_le_iff₀ hn).2 (by simpa))⟩
  rw [measureReal_def, unitLaw, Measure.restrict_apply (show MeasurableSet (bin a b n i) from
    measurableSet_Ioc), inter_eq_left.mpr hsub, bin, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab hn.le)), sub_div]

private theorem charFun_mark {m : ℕ} (a b : Fin m → ℝ) (n : ℕ) (t : Vec m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (bin a b n i) (bin a b n j)) :
    charFun (unitLaw.map (mark a b n)) t =
      1 + ∑ i, (unitLaw.real (bin a b n i) : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
  classical
  let g (i : Fin m) : ℝ → ℂ :=
    (bin a b n i).indicator (fun _ ↦ Complex.exp ((t i : ℂ) * Complex.I) - 1)
  have hg (i : Fin m) : Integrable (g i) unitLaw :=
    (integrable_const _).indicator measurableSet_Ioc
  have hpoint (u : ℝ) :
      Complex.exp (↑⟪mark a b n u, t⟫_ℝ * Complex.I) = 1 + ∑ i, g i u := by
    by_cases h : ∃ i, u ∈ bin a b n i
    · obtain ⟨i, hi⟩ := h
      have hnot (j) (hj : j ≠ i) : u ∉ bin a b n j :=
        fun hjmem ↦ (Set.disjoint_left.mp (hdisj j i hj)) hjmem hi
      have hmark : mark a b n u = EuclideanSpace.single i 1 := by
        apply PiLp.ext
        intro j
        by_cases hj : j = i
        · subst j
          simp [mark, hi]
        · simp [mark, hnot j hj, hj]
      rw [hmark, Finset.sum_eq_single i (fun j _ hj ↦ by simp [g, hnot j hj]) (by simp)]
      simp [g, hi, EuclideanSpace.inner_single_left]
    · have hnot : ∀ i, u ∉ bin a b n i := not_exists.mp h
      have hmark : mark a b n u = 0 := by
        apply PiLp.ext
        intro j
        simp [mark, hnot]
      simp [g, hnot, hmark]
  rw [charFun_apply, integral_map (measurable_mark a b n).aemeasurable (by fun_prop)]
  simp_rw [hpoint]
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ (fun i _ ↦ hg i)),
    integral_const, integral_finsetSum _ (fun i _ ↦ hg i)]
  rw [probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [g]
  rw [integral_indicator_const _ (show MeasurableSet (bin a b n i) from measurableSet_Ioc),
    Complex.real_smul]

private theorem charFun_poissonVec {m : ℕ} (rates : Fin m → ℝ≥0) (t : Vec m) :
    charFun ((Measure.pi (fun i ↦ poissonMeasure (rates i))).map poissonVec) t =
      Complex.exp (∑ i, (rates i : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
  classical
  have hsum : poissonVec = fun x : Fin m → ℕ ↦ ∑ i, EuclideanSpace.single i (x i : ℝ) := by
    funext x
    apply PiLp.ext
    intro j
    simp only [poissonVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply]
    change _ = ∑ i : Fin m, (EuclideanSpace.single i (x i : ℝ)) j
    simp
  rw [hsum, charFun_pi_sum (fun i ↦ poissonMeasure (rates i))
    (fun i (x : ℕ) ↦ EuclideanSpace.single i (x : ℝ)) (fun _ ↦ .of_discrete), Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← charFun_map_cast_poissonMeasure (rates i) (t i), charFun_apply_real, charFun_apply,
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  congr with x
  simp [EuclideanSpace.inner_single_left, mul_comm]

/-- The joint law of the counts in disjoint shrinking intervals has an
independent Poisson limit. -/
private theorem poisson_vector_limit {m : ℕ} (a b : Fin m → ℝ) (rates : Fin m → ℝ≥0)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hrates : ∀ i, (rates i : ℝ) = b i - a i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))) :
    Tendsto (fun n ↦ law (uniformSample n) (measurable_binCounts a b n)) atTop
      (𝓝 (law (Measure.pi (fun i ↦ poissonMeasure (rates i)))
        (show Measurable poissonVec from .of_discrete))) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  change Tendsto (fun n ↦ charFun ((uniformSample n).map (binCounts a b n)) t) atTop
    (𝓝 (charFun ((Measure.pi (fun i ↦ poissonMeasure (rates i))).map poissonVec) t))
  rw [charFun_poissonVec]
  refine (Complex.tendsto_one_add_div_pow_exp _).congr' ?_
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, b i ≤ (n : ℝ) :=
    eventually_all.2 fun i ↦ (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b i)
  filter_upwards [hb, eventually_ge_atTop 1] with n hnB hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : ∀ i j, i ≠ j → Disjoint (bin a b n i) (bin a b n j) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro u hui huj
    have hm (k) (hu : u ∈ bin a b n k) : u * n ∈ Ioc (a k) (b k) :=
      ⟨(div_lt_iff₀ hn0).1 hu.1, (le_div_iff₀ hn0).1 hu.2⟩
    exact (Set.disjoint_left.1 (hdisj i j hij)) (hm i hui) (hm j huj)
  rw [binCounts_eq_sum, uniformSample, charFun_pi_sum _ _ (fun _ ↦ measurable_mark a b n),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, charFun_mark a b n t hd]
  congr 2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_bin hn0 (ha i) (hab i) (hnB i)]
  push_cast
  rw [← Complex.ofReal_sub, ← hrates i]
  ring

private def lowerEvent (n : ℕ) (z : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ k : Fin n, k.val + 1 ≤ countLE x (threshold n (k.val + 1) z)}

private theorem measurable_lowerEvent (n : ℕ) (z : ℝ) :
    MeasurableSet (lowerEvent n z) := by
  have heq : lowerEvent n z = ⋃ k : Fin n,
      (fun x ↦ (intervalCount x (Iic (threshold n (k.val + 1) z)) : ℝ)) ⁻¹'
        Ici ((k.val + 1 : ℕ) : ℝ) := by
    ext x
    simp only [lowerEvent, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Ici, Nat.cast_le]
    rfl
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ici.preimage
    (measurable_cast_intervalCount n measurableSet_Iic)

private theorem scaled_threshold_lower (n k : ℕ) (hk : k ≤ n) (z : ℝ) :
    (k : ℝ) - |z| * Real.sqrt k ≤ ((n : ℝ) + 1) * threshold n k z := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hK : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hdiv : 0 ≤ ((n : ℝ) + 1 - k) / (n + 2) :=
    div_nonneg (by linarith) (by positivity)
  have hratio : ((n : ℝ) + 1 - k) / (n + 2) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hEq : ((n : ℝ) + 1) * deviation n k =
      Real.sqrt ((k : ℝ) * (((n : ℝ) + 1 - k) / (n + 2))) := by
    unfold deviation
    rw [show (k : ℝ) * ((n : ℝ) + 1 - k) / (((n : ℝ) + 1)^2 * ((n : ℝ) + 2)) =
        ((k : ℝ) * (((n : ℝ) + 1 - k) / (n + 2))) / ((n : ℝ) + 1)^2 by
          field_simp [hN.ne', show (n : ℝ) + 2 ≠ 0 by positivity],
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hdiv), Real.sqrt_sq hN.le]
    field_simp
  have hBound : ((n : ℝ) + 1) * deviation n k ≤ Real.sqrt k := by
    rw [hEq]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg _) hratio)
  have hNonneg : 0 ≤ ((n : ℝ) + 1) * deviation n k :=
    mul_nonneg hN.le (Real.sqrt_nonneg _)
  have h₁ := mul_le_mul_of_nonpos_left hBound (neg_nonpos.mpr (abs_nonneg z))
  have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le z) hNonneg
  have hscale : ((n : ℝ) + 1) * threshold n k z =
      (k : ℝ) + z * (((n : ℝ) + 1) * deviation n k) := by
    unfold threshold mean
    field_simp
  rw [hscale]
  linarith

private theorem threshold_covers_bin (z : ℝ) {D r n : ℕ} {b : ℝ}
    (hD : 2 * |z| + 2 ≤ (D : ℝ)) (hDr : D ≤ r) (hr : 0 < r)
    (hb : b ≤ (r : ℝ)^2 + r) (hbn : b ≤ n) (hn : r^2 + D*r ≤ n) :
    b / (n : ℝ) ≤ threshold n (r^2 + D*r) z := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hnr : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) hn)
  have hsqrt : Real.sqrt ((r^2 + D*r : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    push_cast
    have := mul_le_mul_of_nonneg_right
      (show (D : ℝ) ≤ r by exact_mod_cast hDr) hr0.le
    nlinarith
  have hprod₁ := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg z)
  have hprod₂ := mul_le_mul_of_nonneg_right hD hr0.le
  have hL : b + 1 ≤ ((n : ℝ) + 1) * threshold n (r^2 + D*r) z := by
    refine le_trans ?_ (scaled_threshold_lower n _ hn z)
    push_cast at hprod₁ ⊢
    nlinarith only [hb, hr1, hprod₁, hprod₂]
  have hL' := mul_le_mul_of_nonneg_right hL hnr.le
  apply (div_le_iff₀ hnr).2
  have hs : b * ((n : ℝ) + 1) ≤ (threshold n (r^2 + D*r) z * (n : ℝ)) * ((n : ℝ) + 1) := by
    nlinarith only [hL', hbn]
  exact le_of_mul_le_mul_right hs (by positivity)

private def endpoints (R D : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => let a := endpoints R D i; a + (R + D + a + 1)^2

private def radius (R D i : ℕ) : ℕ := R + D + endpoints R D i + 1

private theorem endpoints_succ (R D i : ℕ) :
    endpoints R D (i+1) = endpoints R D i + (radius R D i)^2 := rfl

private theorem endpoints_mono (R D : ℕ) : Monotone (endpoints R D) :=
  monotone_nat_of_le_succ fun i ↦ by rw [endpoints_succ]; omega

private def failureBox {m : ℕ} (k : Fin m → ℕ) : Set (Vec m) :=
  {v | ∀ i, v i + 1 ≤ (k i : ℝ)}

private theorem failureBox_closed {m : ℕ} (k : Fin m → ℕ) : IsClosed (failureBox k) := by
  rw [show failureBox k = ⋂ i : Fin m, {v : Vec m | v i + 1 ≤ (k i : ℝ)} by
    ext v; simp [failureBox]]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).add continuous_const

private theorem poisson_failureBox_bound {m : ℕ} (r k : Fin m → ℕ) (q : ℝ≥0∞)
    (htail : ∀ i, q ≤ poissonMeasure (squareRate (r i)) {x | k i ≤ x}) :
    ((Measure.pi (fun i ↦ poissonMeasure (squareRate (r i)))).map poissonVec)
        (failureBox k) ≤ (1 - q)^m := by
  have heq : poissonVec ⁻¹' failureBox k = Set.univ.pi (fun i ↦ {x : ℕ | x < k i}) := by
    ext x
    change (∀ i, (x i : ℝ) + 1 ≤ (k i : ℝ)) ↔ x ∈ _
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ by
      exact_mod_cast (show x i + 1 ≤ k i ↔ x i < k i by omega)
  rw [Measure.map_apply Measurable.of_discrete (failureBox_closed k).measurableSet, heq,
    Measure.pi_pi]
  calc
    _ ≤ ∏ _i : Fin m, (1 - q) := by
      refine Finset.prod_le_prod' fun i _ ↦ ?_
      have hcomp : {x : ℕ | x < k i} = {x : ℕ | k i ≤ x}ᶜ := by ext x; simp
      rw [hcomp, prob_compl_eq_one_sub
        (show MeasurableSet {x : ℕ | k i ≤ x} from .of_discrete)]
      exact tsub_le_tsub_left (htail i) _
    _ = _ := by simp

private theorem lower_limit (z : ℝ) :
    Tendsto (fun n : ℕ ↦ lowerCDF n z) atTop (𝓝 1) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (2 * |z| + 2)
  obtain ⟨q, R, hq0, hq1, htail⟩ := poisson_tail D
  refine tendsto_order.2 ⟨?_, fun c hc ↦ Eventually.of_forall fun n ↦
    lt_of_le_of_lt ((measureReal_mono (subset_univ (lowerEvent n z))).trans_eq
      probReal_univ) hc⟩
  intro c hc
  have hε : 0 < ENNReal.ofReal (1-c) := by positivity
  obtain ⟨m, hm⟩ := (eventually_atTop.1 ((tendsto_order.1
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self (by simp) (by simp) (ne_of_gt hq0)))).2 _ hε))
  let a (i : Fin m) : ℝ := endpoints R D i.val
  let b (i : Fin m) : ℝ := endpoints R D (i.val+1)
  -- The new interval has length r²/n and its left endpoint is at most r/n.
  let r (i : Fin m) : ℕ := radius R D i.val
  let k (i : Fin m) : ℕ := (r i)^2 + D*r i
  have hr (i : Fin m) : R ≤ r i ∧ D ≤ r i ∧ 0 < r i ∧ endpoints R D i.val ≤ r i := by
    dsimp [r, radius]
    omega
  have hab (i : Fin m) : b i = a i + (r i : ℝ)^2 := by
    dsimp [a, b, r]
    rw [endpoints_succ]
    push_cast
    rfl
  have hd : ∀ i j : Fin m, i ≠ j → Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
    have aux (i j : Fin m) (hij : i < j) : Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
      have h : b i ≤ a j := by
        dsimp [a, b]
        exact_mod_cast endpoints_mono R D (show i.val + 1 ≤ j.val from hij)
      exact Set.disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge (hx.2.trans h) hy.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h
    · exact (aux j i h).symm
  have hlim := poisson_vector_limit a b (fun i ↦ squareRate (r i))
    (fun _ ↦ Nat.cast_nonneg _) (fun i ↦ by rw [hab]; exact le_add_of_nonneg_right (sq_nonneg _))
    (fun i ↦ by rw [hab]; push_cast; ring) hd
  have hL := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (failureBox_closed k)
  have hB := poisson_failureBox_bound r k q (fun i ↦ htail _ (hr i).1)
  have he : ∀ᶠ n in atTop, ((uniformSample n).map (binCounts a b n)) (failureBox k)
      < ENNReal.ofReal (1-c) := by
    exact eventually_lt_of_limsup_lt ((hL.trans hB).trans_lt (hm m le_rfl))
  have hN : ∀ᶠ n : ℕ in atTop, ∀ i : Fin m, k i ≤ n ∧ b i ≤ (n : ℝ) :=
    eventually_all.2 fun i ↦ (eventually_ge_atTop (k i)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b i))
  filter_upwards [he, hN] with n hn hnN
  rw [Measure.map_apply (measurable_binCounts a b n) (failureBox_closed k).measurableSet] at hn
  have hsub : (lowerEvent n z)ᶜ ⊆ binCounts a b n ⁻¹' failureBox k := by
    intro x hx
    change ¬ (∃ j : Fin n, j.val+1 ≤ countLE x (threshold n (j.val+1) z)) at hx
    intro i
    have hk0 : 0 < k i := by
      have := (hr i).2.2.1
      dsimp [k]
      positivity
    let j : Fin n := ⟨k i - 1, by have := (hnN i).1; omega⟩
    have hj : j.val + 1 = k i := by dsimp [j]; omega
    have hlt : countLE x (threshold n (k i) z) < k i := by
      apply lt_of_not_ge
      intro h
      exact hx ⟨j, by rwa [hj]⟩
    have hcover : b i / (n : ℝ) ≤ threshold n (k i) z :=
      threshold_covers_bin z hD (hr i).2.1 (hr i).2.2.1
        (by
          rw [hab]
          have hh : a i ≤ (r i : ℝ) := by
            change (endpoints R D i.val : ℝ) ≤ (r i : ℝ)
            exact_mod_cast (hr i).2.2.2
          linarith)
        (hnN i).2 (hnN i).1
    have hcount : intervalCount x (bin a b n i) ≤ countLE x (threshold n (k i) z) := by
      classical
      apply Finset.card_le_card
      intro l hl
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.2.trans hcover⟩
    change (intervalCount x (bin a b n i) : ℝ) + 1 ≤ (k i : ℝ)
    exact_mod_cast (show intervalCount x (bin a b n i) + 1 ≤ k i by omega)
  have hfail : (uniformSample n).real (lowerEvent n z)ᶜ < 1-c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 ((measure_mono hsub).trans_lt hn)
  have heq := probReal_compl_eq_one_sub (measurable_lowerEvent n z)
    (μ := uniformSample n)
  change c < (uniformSample n).real (lowerEvent n z)
  linarith

private theorem reflected_rank {n : ℕ} (k : Fin n) :
    (k.rev.val + 1) + (k.val + 1) = n + 1 := by
  have := k.isLt
  rw [Fin.val_rev]
  omega

private theorem reflected_threshold {n : ℕ} (k : Fin n) (y : ℝ) :
    threshold n (k.rev.val+1) (-y-1) < 1 - threshold n (k.val+1) y := by
  have hsum : ((k.rev.val+1 : ℕ) : ℝ) + ((k.val+1 : ℕ) : ℝ) = (n : ℝ)+1 := by
    exact_mod_cast reflected_rank k
  have hrev : ((k.rev.val+1 : ℕ) : ℝ) = (n : ℝ)+1 - ((k.val+1 : ℕ) : ℝ) := by
    linarith
  have hmean : mean n (k.rev.val+1) + mean n (k.val+1) = 1 := by
    unfold mean
    rw [← add_div, hsum, div_self (by positivity : (n : ℝ)+1 ≠ 0)]
  have hdev : deviation n (k.rev.val+1) = deviation n (k.val+1) := by
    unfold deviation
    rw [hrev]
    congr 1
    ring
  have hpos : 0 < deviation n (k.val+1) := by
    unfold deviation
    apply Real.sqrt_pos.2
    have hK : ((k.val+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast k.isLt
    exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  unfold threshold
  rw [hdev]
  linarith

private theorem sample_reflection (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → ℝ) i ↦ 1 - x i) (uniformSample n) (uniformSample n) := by
  unfold uniformSample
  refine measurePreserving_pi _ _ fun _ ↦ ?_
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have heq : (fun t : ℝ ↦ 1-t) ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext t
    change (0 ≤ 1 - t ∧ 1 - t ≤ 1) ↔ (0 ≤ t ∧ t ≤ 1)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rwa [heq] at h

private theorem upper_le (y : ℝ) (n : ℕ) :
    upperCDF n y ≤ 1 - lowerCDF n (-y - 1) := by
  classical
  let reflect (x : Fin n → ℝ) (i : Fin n) : ℝ := 1 - x i
  have hsub : {x | ∀ k : Fin n, k.val+1 ≤ countLE x (threshold n (k.val+1) y)}
      ⊆ reflect ⁻¹' (lowerEvent n (-y-1))ᶜ := by
    intro x hx
    change ∀ k : Fin n, k.val+1 ≤ countLE x (threshold n (k.val+1) y) at hx
    change ¬ (∃ k : Fin n, k.val+1 ≤ countLE (reflect x) (threshold n (k.val+1) (-y-1)))
    rintro ⟨k, hk⟩
    let a := threshold n (k.rev.val+1) y
    let b := threshold n (k.val+1) (-y-1)
    have hlt : b < 1 - a := by
      simpa [a, b] using reflected_threshold k.rev y
    have h := hx k.rev
    have hle : countLE (reflect x) b ≤ (Finset.univ.filter (fun i ↦ ¬ x i ≤ a)).card := by
      unfold countLE
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hi' : 1 - x i ≤ b := hi.2
      intro hxi
      linarith
    have hsum : countLE x a + (Finset.univ.filter (fun i ↦ ¬ x i ≤ a)).card = n := by
      unfold countLE
      simpa using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ x i ≤ a))
    change k.rev.val+1 ≤ countLE x a at h
    change k.val+1 ≤ countLE (reflect x) b at hk
    have hrank := reflected_rank k
    omega
  calc
    upperCDF n y ≤ (uniformSample n).real (reflect ⁻¹' (lowerEvent n (-y-1))ᶜ) :=
      measureReal_mono hsub
    _ = (uniformSample n).real (lowerEvent n (-y-1))ᶜ :=
      (sample_reflection n).measureReal_preimage
        (measurable_lowerEvent n (-y-1)).compl.nullMeasurableSet
    _ = 1 - lowerCDF n (-y-1) :=
      probReal_compl_eq_one_sub (measurable_lowerEvent n (-y-1))

theorem limits (y z : ℝ) :
    Tendsto (fun n : ℕ ↦ upperCDF n y) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ lowerCDF n z) atTop (𝓝 1) := by
  refine ⟨?_, lower_limit z⟩
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (lower_limit (-y - 1))
  have h' : Tendsto (fun n : ℕ ↦ 1 - lowerCDF n (-y - 1)) atTop (𝓝 0) := by
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h' (fun _ ↦ measureReal_nonneg) (upper_le y)

end UniformOrderExtrema

theorem OMA.solution : type_of% @OMA.S_mo_453969.main := by
  exact UniformOrderExtrema.limits
