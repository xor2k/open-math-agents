import OMAStatements.S_mo_196438

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
open OMA.S_mo_196438

noncomputable section

private instance convPower_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (convolutionPower ν k) := by
  induction k with
  | zero => rw [convolutionPower]; infer_instance
  | succ k ih => rw [convolutionPower]; infer_instance

private lemma convPower_add (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℕ) :
    convolutionPower ν (a + b) = (convolutionPower ν a).conv (convolutionPower ν b) := by
  induction b with
  | zero => simp [convolutionPower, Measure.conv_dirac_zero]
  | succ b ih =>
    rw [Nat.add_succ, convolutionPower, ih, convolutionPower, Measure.conv_assoc]

private lemma convPower_dirac (a : ℝ) (k : ℕ) :
    convolutionPower (Measure.dirac a) k = Measure.dirac ((k : ℝ) * a) := by
  induction k with
  | zero => simp [convolutionPower]
  | succ k ih =>
    rw [convolutionPower, ih, Measure.dirac_conv_dirac]
    push_cast
    ring_nf

-- An integrable slice of the squared sum gives the second moment of either summand.
private lemma memLp_of_conv (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (h : Integrable (fun x : ℝ => x ^ 2) (α.conv β)) :
    MemLp id 2 β := by
  have hp : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (α.prod β) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
  obtain ⟨a, ha⟩ := hp.prod_right_ae.exists
  have ha' : MemLp (fun b : ℝ => a + b) 2 β :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 ha
  convert ha'.sub (memLp_const (μ := β) a) using 1
  ext b
  simp

private lemma convPower_moments (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (k : ℕ) :
    MemLp id 2 (convolutionPower ν k) ∧
    (∫ x, x ∂convolutionPower ν k) = (k : ℝ) * (∫ x, x ∂ν) ∧
    variance id (convolutionPower ν k) = (k : ℝ) * variance id ν := by
  induction k with
  | zero =>
    simp only [convolutionPower, variance_dirac, Nat.cast_zero, zero_mul, integral_dirac,
      and_true]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_dirac (by simp))
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    let α := convolutionPower ν k
    change MemLp id 2 (α.conv ν) ∧ _ ∧ _
    have madd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    have mp : MemLp (fun p : ℝ × ℝ => p.1 + p.2) 2 (α.prod ν) :=
      (hp.comp_fst ν).add (hν.comp_snd α)
    have iα : Integrable id α :=
      memLp_one_iff_integrable.1 (hp.mono_exponent (by norm_num))
    have iν : Integrable id ν :=
      memLp_one_iff_integrable.1 (hν.mono_exponent (by norm_num))
    refine ⟨(memLp_map_measure_iff (by fun_prop) madd.aemeasurable).2 mp, ?_, ?_⟩
    · change (∫ x, id x ∂(α.prod ν).map _) = _
      rw [integral_map madd.aemeasurable (by fun_prop)]
      change (∫ p : ℝ × ℝ, id p.1 + id p.2 ∂(α.prod ν)) = _
      rw [integral_add (iα.comp_fst ν) (iν.comp_snd α),
        ← integral_map measurable_fst.aemeasurable (by fun_prop : AEStronglyMeasurable id _),
        ← integral_map measurable_snd.aemeasurable (by fun_prop : AEStronglyMeasurable id _),
        (measurePreserving_fst (μ := α) (ν := ν)).map_eq,
        (measurePreserving_snd (μ := α) (ν := ν)).map_eq]
      change (∫ x, x ∂convolutionPower ν k) + _ = _
      rw [hm, Nat.cast_succ]
      simp only [id_eq]
      ring
    · change variance id ((α.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2)) = _
      rw [variance_id_map madd.aemeasurable]
      change variance (fun p : ℝ × ℝ => id p.1 + id p.2) ((convolutionPower ν k).prod ν) = _
      rw [variance_add_prod hp hν]
      rw [hv, Nat.cast_succ]
      ring

private def poissonWeight (r : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)

private lemma poissonWeight_nonneg (r : ℝ≥0) (k : ℕ) : 0 ≤ poissonWeight r k := by
  unfold poissonWeight
  positivity

private lemma poissonWeight_step (r : ℝ≥0) (k : ℕ) :
    poissonWeight r (k + 1) * ((k : ℝ) + 1) = (r : ℝ) * poissonWeight r k := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp


-- Shifting the Poisson series gives its first and second factorial moments.
private lemma poissonWeight_first (r : ℝ≥0) :
    HasSum (fun k : ℕ => poissonWeight r k * (k : ℝ)) (r : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  have hw : HasSum (poissonWeight r) 1 := hasSum_one_poissonMeasure r
  simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_succ,
    poissonWeight_step, mul_one] using hw.mul_left (r : ℝ)

private lemma poissonWeight_factorialSecond (r : ℝ≥0) :
    HasSum (fun k : ℕ => poissonWeight r k * ((k : ℝ) * ((k : ℝ) - 1))) ((r : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
    Nat.cast_succ, add_sub_cancel_right, ← mul_assoc, poissonWeight_step]
  simpa only [pow_two, mul_assoc] using (poissonWeight_first r).mul_left (r : ℝ)

private lemma poissonWeight_centeredSecond (r : ℝ≥0) :
    HasSum (fun k : ℕ => poissonWeight r k * ((k : ℝ) - (r : ℝ)) ^ 2) (r : ℝ) := by
  have hw : HasSum (poissonWeight r) 1 := hasSum_one_poissonMeasure r
  have h := (((poissonWeight_factorialSecond r).add (poissonWeight_first r)).sub
    ((poissonWeight_first r).mul_left (2 * (r : ℝ)))).add
      (hw.mul_left ((r : ℝ) ^ 2))
  have hval : (r : ℝ) ^ 2 + r - 2 * r * r + (r : ℝ) ^ 2 * 1 = r := by ring
  rw [hval] at h
  have heq : (fun k : ℕ => poissonWeight r k * ((k : ℝ) - (r : ℝ)) ^ 2) =
      fun k : ℕ => poissonWeight r k * ((k : ℝ) * ((k : ℝ) - 1)) + poissonWeight r k * (k : ℝ) -
        (2 * (r : ℝ)) * (poissonWeight r k * (k : ℝ)) + (r : ℝ) ^ 2 * poissonWeight r k := by
    funext k
    ring
  rwa [heq]

-- The inequality (|k - r| - √r)² ≥ 0 bounds the first absolute centered moment.
private lemma poissonWeight_centeredAbs (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    Summable (fun k : ℕ => poissonWeight r k * |(k : ℝ) - (r : ℝ)|) ∧
    (∑' k : ℕ, poissonWeight r k * |(k : ℝ) - (r : ℝ)|) ≤ Real.sqrt (r : ℝ) := by
  let s := Real.sqrt (r : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hss : s ^ 2 = (r : ℝ) := Real.sq_sqrt hr.le
  have h : HasSum (fun k : ℕ =>
      (poissonWeight r k * ((k : ℝ) - (r : ℝ)) ^ 2 + poissonWeight r k * (r : ℝ)) /
        (2 * s)) s := by
    have hw : HasSum (poissonWeight r) 1 := hasSum_one_poissonMeasure r
    have heq : ((r : ℝ) + 1 * r) / (2 * s) = s := by
      rw [div_eq_iff (by positivity)]
      nlinarith
    simpa only [heq] using ((poissonWeight_centeredSecond r).add
      (hw.mul_right (r : ℝ))).div_const (2 * s)
  have hn k : 0 ≤ poissonWeight r k * |(k : ℝ) - (r : ℝ)| :=
    mul_nonneg (poissonWeight_nonneg r k) (abs_nonneg _)
  have hb (k : ℕ) : poissonWeight r k * |(k : ℝ) - (r : ℝ)| ≤
      (poissonWeight r k * ((k : ℝ) - (r : ℝ)) ^ 2 + poissonWeight r k * (r : ℝ)) /
        (2 * s) := by
    rw [← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (poissonWeight_nonneg r k)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|(k : ℝ) - (r : ℝ)| - s), sq_abs ((k : ℝ) - (r : ℝ))]
  have hsum := Summable.of_nonneg_of_le hn hb h.summable
  exact ⟨hsum, (Summable.tsum_le_tsum hb hsum h.summable).trans_eq h.tsum_eq⟩

private lemma poisson_as_sum (r : ℝ≥0) :
    poissonMeasure r = Measure.sum (fun k : ℕ => poissonMeasure r {k} • Measure.dirac k) := by
  simp_rw [poissonMeasure_singleton]
  rfl

private lemma poisson_tsum_singleton (r : ℝ≥0) :
    (∑' k : ℕ, poissonMeasure r {k}) = 1 := by
  calc
    (∑' k : ℕ, poissonMeasure r {k}) =
        (Measure.sum (fun k : ℕ => poissonMeasure r {k} • Measure.dirac k)) univ := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    _ = poissonMeasure r univ := congrArg (fun m : Measure ℕ => m univ) (poisson_as_sum r).symm
    _ = 1 := measure_univ

private lemma sum_poisson_probability {E : Type*} [MeasurableSpace E]
    (r : ℝ≥0) (m : ℕ → Measure E) (hm : ∀ k, IsProbabilityMeasure (m k)) :
    IsProbabilityMeasure (Measure.sum (fun k => poissonMeasure r {k} • m k)) := by
  refine ⟨?_⟩
  simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    (hm _).measure_univ, smul_eq_mul, mul_one] using poisson_tsum_singleton r

private instance compoundPoisson_probability (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (compoundPoisson n ν) :=
  sum_poisson_probability n _ inferInstance

private lemma map_sum_poisson {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (r : ℝ≥0) (m : ℕ → Measure E) {f : E → F} (hf : Measurable f) :
    (Measure.sum (fun k => poissonMeasure r {k} • m k)).map f =
      Measure.sum (fun k => poissonMeasure r {k} • (m k).map f) := by
  rw [Measure.map_sum hf.aemeasurable]
  simp only [Measure.map_smul]

private lemma sum_poisson_const {E : Type*} [MeasurableSpace E] (r : ℝ≥0) (m : Measure E) :
    Measure.sum (fun k : ℕ => poissonMeasure r {k} • m) = m := by
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right, poisson_tsum_singleton,
    one_mul]

-- The smaller sum is shared, and the longer sum adds an independent excess.
private def countCouplingFn (n k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if k ≤ n then (p.1 + p.2, p.1) else (p.1, p.1 + p.2)

private lemma measurable_countCouplingFn (n k : ℕ) : Measurable (countCouplingFn n k) := by
  by_cases h : k ≤ n
  · have heq : countCouplingFn n k = (fun p => (p.1 + p.2, p.1)) := by
      funext p
      simp [countCouplingFn, h]
    rw [heq]
    fun_prop
  · have heq : countCouplingFn n k = (fun p => (p.1, p.1 + p.2)) := by
      funext p
      simp [countCouplingFn, h]
    rw [heq]
    fun_prop

private def countCoupling (ν : Measure ℝ) (n k : ℕ) : Measure (ℝ × ℝ) :=
  ((convolutionPower ν (min n k)).prod (convolutionPower ν ((n - k) + (k - n)))).map
    (countCouplingFn n k)

private instance countCoupling_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (n k : ℕ) :
    IsProbabilityMeasure (countCoupling ν n k) :=
  Measure.isProbabilityMeasure_map (measurable_countCouplingFn n k).aemeasurable

private lemma countCoupling_marginals (ν : Measure ℝ) [IsProbabilityMeasure ν] (n k : ℕ) :
    (countCoupling ν n k).map Prod.fst = convolutionPower ν n ∧
    (countCoupling ν n k).map Prod.snd = convolutionPower ν k := by
  simp only [countCoupling, Measure.map_map measurable_fst (measurable_countCouplingFn n k),
    Measure.map_map measurable_snd (measurable_countCouplingFn n k)]
  by_cases h : k ≤ n
  · have hn : k + (n - k) = n := by omega
    simp only [countCouplingFn, if_pos h, min_eq_right h, Nat.sub_eq_zero_of_le h, add_zero,
      Function.comp_def]
    constructor
    · change (convolutionPower ν k).conv (convolutionPower ν (n - k)) = _
      rw [← convPower_add, hn]
    · exact measurePreserving_fst.map_eq
  · have h' : n ≤ k := by omega
    have hk : n + (k - n) = k := by omega
    simp only [countCouplingFn, if_neg h, min_eq_left h', Nat.sub_eq_zero_of_le h', zero_add,
      Function.comp_def]
    constructor
    · exact measurePreserving_fst.map_eq
    · change (convolutionPower ν n).conv (convolutionPower ν (k - n)) = _
      rw [← convPower_add, hk]

private lemma countCoupling_cost (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (n k : ℕ) :
    Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) (countCoupling ν n k) ∧
    (∫ z, (z.1 - z.2) ^ 2 ∂countCoupling ν n k) =
      |(k : ℝ) - (n : ℝ)| * variance id ν +
        ((k : ℝ) - (n : ℝ)) ^ 2 * (∫ x, x ∂ν) ^ 2 := by
  let d := (n - k) + (k - n)
  let α := convolutionPower ν (min n k)
  let β := convolutionPower ν d
  have hf : Measurable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) := by fun_prop
  have heq : (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) ∘ countCouplingFn n k =
      (fun x : ℝ => x ^ 2) ∘ Prod.snd := by
    funext p
    by_cases h : k ≤ n
    · simp [countCouplingFn, h]
    · simp [countCouplingFn, h]
  obtain ⟨hp, hm, hv⟩ := convPower_moments ν hν d
  have hmap : (α.prod β).map Prod.snd = β := measurePreserving_snd.map_eq
  have hd : (d : ℝ) = |(k : ℝ) - (n : ℝ)| := by
    dsimp [d]
    by_cases h : k ≤ n
    · have h' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h')]
    · have h' : n ≤ k := by omega
      have h'' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h'
      rw [Nat.sub_eq_zero_of_le h', zero_add, Nat.cast_sub h', abs_of_nonneg (sub_nonneg.2 h'')]
  unfold countCoupling
  change Integrable _ ((α.prod β).map (countCouplingFn n k)) ∧
    (∫ z, (z.1 - z.2) ^ 2 ∂((α.prod β).map (countCouplingFn n k))) = _
  constructor
  · rw [integrable_map_measure hf.aestronglyMeasurable
      (measurable_countCouplingFn n k).aemeasurable, heq,
      ← integrable_map_measure (by fun_prop) measurable_snd.aemeasurable, hmap]
    exact hp.integrable_sq
  · rw [integral_map (measurable_countCouplingFn n k).aemeasurable hf.aestronglyMeasurable]
    change (∫ p, (((fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) ∘ countCouplingFn n k) p) ∂α.prod β) = _
    rw [heq]
    change (∫ p : ℝ × ℝ, p.2 ^ 2 ∂α.prod β) = _
    rw [← integral_map measurable_snd.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _), hmap]
    have hm₂ := variance_eq_sub hp
    change variance id β = (∫ x, x ^ 2 ∂β) - (∫ x, x ∂β) ^ 2 at hm₂
    change (∫ x, x ^ 2 ∂β) = _
    rw [show (∫ x, x ^ 2 ∂β) = variance id β + (∫ x, x ∂β) ^ 2 by linarith]
    change variance id (convolutionPower ν d) + (∫ x, x ∂convolutionPower ν d) ^ 2 = _
    rw [hm, hv, hd, mul_pow, sq_abs]

-- Mixing the fixed-count couplings over the Poisson count gives the two desired marginals.
private lemma quadratic_coupling (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n)
    (h2 : Integrable (fun x : ℝ => x ^ 2) (convolutionPower ν n)) :
    ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = convolutionPower ν n ∧ γ.map Prod.snd = compoundPoisson n ν ∧
      Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) γ ∧
      (∫ z, (z.1 - z.2) ^ 2 ∂γ) ≤ quadraticError (convolutionPower ν n) n := by
  have hν : MemLp id 2 ν := by
    cases n with
    | zero => omega
    | succ k =>
      rw [convolutionPower] at h2
      exact memLp_of_conv (convolutionPower ν k) ν h2
  let r : ℝ≥0 := n
  let v := variance id ν
  let m := ∫ x, x ∂ν
  let f := fun z : ℝ × ℝ => (z.1 - z.2) ^ 2
  let ρ := fun k : ℕ => poissonMeasure r {k} • countCoupling ν n k
  let γ := Measure.sum ρ
  have r_eq : (r : ℝ) = (n : ℝ) := by simp [r]
  have hr : 0 < (r : ℝ) := by rw [r_eq]; exact_mod_cast hn
  obtain ⟨ha, ha_le⟩ := poissonWeight_centeredAbs r hr
  have hb := poissonWeight_centeredSecond r
  have hcost (k : ℕ) : (∫ z, f z ∂ρ k) =
      (poissonWeight r k * |(k : ℝ) - (r : ℝ)|) * v +
        (poissonWeight r k * ((k : ℝ) - (r : ℝ)) ^ 2) * m ^ 2 := by
    dsimp only [ρ]
    rw [integral_smul_measure, (countCoupling_cost ν hν n k).2]
    change (poissonMeasure r).real {k} * _ = _
    rw [poissonMeasure_real_singleton]
    change poissonWeight r k * _ = _
    rw [r_eq]
    ring
  have hsum : Summable (fun k => ∫ z, f z ∂ρ k) := by
    simp_rw [hcost]
    exact (ha.mul_right v).add (hb.summable.mul_right (m ^ 2))
  have hi : Integrable f γ := by
    apply integrable_sum_measure
    · intro k
      exact (countCoupling_cost ν hν n k).1.smul_measure (measure_ne_top _ _)
    · have hnorm (z : ℝ × ℝ) : ‖f z‖ = f z := Real.norm_of_nonneg (sq_nonneg _)
      simpa only [hnorm] using hsum
  refine ⟨γ, sum_poisson_probability r _ inferInstance, ?_, ?_, hi, ?_⟩
  · change (Measure.sum (fun k => poissonMeasure r {k} • countCoupling ν n k)).map _ = _
    rw [map_sum_poisson r _ measurable_fst]
    simp_rw [(countCoupling_marginals ν n _).1]
    exact sum_poisson_const r _
  · change (Measure.sum (fun k => poissonMeasure r {k} • countCoupling ν n k)).map _ = _
    rw [map_sum_poisson r _ measurable_snd]
    simp_rw [(countCoupling_marginals ν n _).2]
    rfl
  · change (∫ z, f z ∂γ) ≤ _
    rw [integral_sum_measure hi]
    simp_rw [hcost]
    rw [Summable.tsum_add (ha.mul_right v) (hb.summable.mul_right (m ^ 2)),
      tsum_mul_right, tsum_mul_right, hb.tsum_eq]
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_right ha_le (variance_nonneg id ν)) (le_refl ((r : ℝ) * m ^ 2))
    refine hbound.trans_eq ?_
    obtain ⟨_, hm, hv⟩ := convPower_moments ν hν n
    rw [quadraticError, hm, hv, ← r_eq]
    change Real.sqrt (r : ℝ) * v + r * m ^ 2 =
      (r : ℝ) * v / Real.sqrt (r : ℝ) + ((r : ℝ) * m) ^ 2 / (r : ℝ)
    have hs := Real.sqrt_pos.2 hr
    have hsq := Real.sq_sqrt hr.le
    field_simp
    linear_combination v * hsq

-- Outside the quadratic tail event, the two lower half-lines differ by at most a shift of h.
private lemma cdf_smoothing (μ ξ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ]
    (hμ : γ.map Prod.fst = μ) (hξ : γ.map Prod.snd = ξ)
    (hi : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) γ)
    (B : ℝ) (hB : (∫ z, (z.1 - z.2) ^ 2 ∂γ) ≤ B)
    (L : ℝ) (hL : ∀ x y : ℝ, |cdf μ x - cdf μ y| ≤ L * |x - y|)
    (x h : ℝ) (hh : 0 < h) :
    |cdf ξ x - cdf μ x| ≤ L * h + B / h ^ 2 := by
  let T := {z : ℝ × ℝ | h ^ 2 ≤ (z.1 - z.2) ^ 2}
  let A (y : ℝ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic y
  let D (y : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic y
  have hT : γ.real T ≤ B / h ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hp : (0 : (ℝ × ℝ) → ℝ) ≤ᵐ[γ] (fun z => (z.1 - z.2) ^ 2) :=
      ae_of_all γ (fun z : ℝ × ℝ => sq_nonneg (z.1 - z.2))
    exact (mul_meas_ge_le_integral_of_nonneg hp hi (h ^ 2)).trans hB
  have hA (y : ℝ) : γ.real (A y) = cdf μ y := by
    rw [cdf_eq_real, ← hμ, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst measurableSet_Iic]
  have hD (y : ℝ) : γ.real (D y) = cdf ξ y := by
    rw [cdf_eq_real, ← hξ, measureReal_def, measureReal_def,
      Measure.map_apply measurable_snd measurableSet_Iic]
  have hgap (z : ℝ × ℝ) (hz : z ∉ T) : |z.1 - z.2| < h := by
    have hs : (z.1 - z.2) ^ 2 < h ^ 2 := lt_of_not_ge hz
    by_contra! hle
    have hsq : h ^ 2 ≤ |z.1 - z.2| ^ 2 := by gcongr
    rw [sq_abs] at hsq
    exact (not_le_of_gt hs) hsq
  have hupper : D x ⊆ A (x + h) ∪ T := by
    intro z hz
    by_cases hzT : z ∈ T
    · exact Or.inr hzT
    · have hlt := (abs_lt.mp (hgap z hzT)).2
      change z.2 ≤ x at hz
      exact Or.inl (show z.1 ≤ x + h by linarith)
  have hlower : A (x - h) ⊆ D x ∪ T := by
    intro z hz
    by_cases hzT : z ∈ T
    · exact Or.inr hzT
    · have hlt := (abs_lt.mp (hgap z hzT)).1
      change z.1 ≤ x - h at hz
      exact Or.inl (show z.2 ≤ x by linarith)
  have hu := (measureReal_mono (μ := γ) hupper).trans (measureReal_union_le _ _)
  have hd := (measureReal_mono (μ := γ) hlower).trans (measureReal_union_le _ _)
  rw [hD, hA] at hu
  rw [hA, hD] at hd
  have hu' := (le_abs_self (cdf μ (x + h) - cdf μ x)).trans (hL (x + h) x)
  have hd' := (le_abs_self (cdf μ x - cdf μ (x - h))).trans (hL x (x - h))
  rw [show x + h - x = h by ring, abs_of_pos hh] at hu'
  rw [show x - (x - h) = h by ring, abs_of_pos hh] at hd'
  exact abs_le.2 ⟨by linarith, by linarith⟩

private def centeredPoisson (r : ℝ≥0) : Measure ℝ :=
  Po(ℝ, r).map (fun x : ℝ => x - (r : ℝ))

private instance centeredPoisson_probability (r : ℝ≥0) :
    IsProbabilityMeasure (centeredPoisson r) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

private lemma centeredPoisson_char (r : ℝ≥0) (t : ℝ) :
    charFun (centeredPoisson r) t =
      Complex.exp ((r : ℝ) * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)) := by
  unfold centeredPoisson
  simp only [sub_eq_add_neg]
  rw [charFun_map_add_const, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private lemma centeredPoisson_one_moments :
    (∫ x, id x ∂centeredPoisson 1) = 0 ∧
    (∫ x, (id ^ 2 : ℝ → ℝ) x ∂centeredPoisson 1) = 1 := by
  have hw : HasSum (poissonWeight 1) 1 := hasSum_one_poissonMeasure 1
  have hfirst : HasSum (fun k : ℕ => poissonWeight 1 k * ((k : ℝ) - 1)) 0 := by
    simpa only [NNReal.coe_one, ← mul_sub_one, sub_self] using (poissonWeight_first 1).sub hw
  have hsecond := poissonWeight_centeredSecond 1
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  constructor
  · rw [centeredPoisson, integral_map (by fun_prop) (by fun_prop),
      integral_map hcast.aemeasurable (by fun_prop), integral_poissonMeasure]
    simpa only [poissonWeight, NNReal.coe_one, smul_eq_mul, id_eq] using hfirst.tsum_eq
  · rw [centeredPoisson, integral_map (by fun_prop) (by fun_prop),
      integral_map hcast.aemeasurable (by fun_prop), integral_poissonMeasure]
    simpa only [poissonWeight, NNReal.coe_one, smul_eq_mul, Pi.pow_apply, id_eq] using hsecond.tsum_eq

private def normalizedPoisson (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(centeredPoisson n).map (fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x),
    Measure.isProbabilityMeasure_map (by fun_prop)⟩

private def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

-- Centered Poisson characteristic functions multiply by adding their rates.
private lemma normalizedPoisson_tendsto :
    Tendsto normalizedPoisson atTop (𝓝 standardGaussian) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  intro t
  have heq (n : ℕ) :
      charFun (normalizedPoisson n : Measure ℝ) t =
        charFun (centeredPoisson 1) ((Real.sqrt (n : ℝ))⁻¹ * t) ^ n := by
    change charFun ((centeredPoisson n).map (fun x => (Real.sqrt (n : ℝ))⁻¹ * x)) t = _
    rw [charFun_map_mul, centeredPoisson_char, centeredPoisson_char, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [heq]
  obtain ⟨hm, hv⟩ := centeredPoisson_one_moments
  have h := tendsto_charFun_inv_sqrt_mul_pow (X := id) (P := centeredPoisson 1)
    measurable_id.aemeasurable hm hv t
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal]
  simpa [Measure.map_id, neg_div] using h

private lemma standardGaussian_atom : gaussianReal 0 1 {0} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)

private lemma standardGaussian_half : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
  let G := gaussianReal 0 1
  have hneg : G.map (fun x : ℝ => -x) = G := by simpa [G] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hp : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by
    ext x
    simp
  have heq : G.real (Iic 0) = G.real (Ici 0) := by
    calc
      G.real (Iic 0) = (G.map (fun x : ℝ => -x)).real (Iic 0) :=
        congrArg (fun m : Measure ℝ => m.real (Iic 0)) hneg.symm
      _ = G.real (Ici 0) := by
        simp only [measureReal_def, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -x))
          measurableSet_Iic, hp]
  have hnull : G.real (Iic 0 ∩ Ici 0) = 0 := by
    rw [show Iic (0 : ℝ) ∩ Ici 0 = {0} by ext x; simp [le_antisymm_iff]]
    change (gaussianReal 0 1 {0}).toReal = 0
    rw [standardGaussian_atom, ENNReal.toReal_zero]
  have hu := measureReal_union_add_inter₀ (μ := G) (s := Iic 0) (t := Ici 0)
    measurableSet_Ici.nullMeasurableSet
  rw [Iic_union_Ici, probReal_univ, hnull, add_zero, ← heq] at hu
  linarith

private lemma compoundPoisson_dirac_map (n : ℕ) (a : ℝ) :
    compoundPoisson n (Measure.dirac a) =
      (poissonMeasure n).map (fun k : ℕ => (k : ℝ) * a) := by
  conv_rhs => rw [poisson_as_sum (n : ℝ≥0)]
  rw [map_sum_poisson _ _ Measurable.of_discrete]
  simp only [compoundPoisson, convPower_dirac, Measure.map_dirac' Measurable.of_discrete]

private lemma normalizedPoisson_Iic (n : ℕ) (hn : 0 < n) :
    (normalizedPoisson n : Measure ℝ) (Iic 0) =
      (compoundPoisson n (Measure.dirac ((n : ℝ)⁻¹))) (Iic 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hnR)
  change ((centeredPoisson n).map (fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x)) (Iic 0) = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have h₀ : (fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x) ⁻¹' Iic 0 = Iic 0 := by
    ext x
    change (Real.sqrt (n : ℝ))⁻¹ * x ≤ 0 ↔ x ≤ 0
    constructor
    · intro hx
      exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hx) hs
    · exact mul_nonpos_of_nonneg_of_nonpos hs.le
  rw [h₀, centeredPoisson, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have h₁ : (fun x : ℝ => x - ((n : ℝ≥0) : ℝ)) ⁻¹' Iic 0 = Iic (n : ℝ) := by
    ext x
    simp
  rw [h₁, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    compoundPoisson_dirac_map, Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  congr 1
  ext k
  change (k : ℝ) ≤ (n : ℝ) ↔ (k : ℝ) * (n : ℝ)⁻¹ ≤ 1
  rw [← div_eq_mul_inv, div_le_iff₀ hnR, one_mul]

private lemma dirac_compoundPoisson_limit :
    Tendsto (fun n : ℕ =>
      |cdf (compoundPoisson n (Measure.dirac ((n : ℝ)⁻¹))) 1 -
        cdf (Measure.dirac (1 : ℝ)) 1|) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hb : (standardGaussian : Measure ℝ) (frontier (Iic 0)) = 0 := by
    rw [frontier_Iic]
    exact standardGaussian_atom
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    normalizedPoisson_tendsto hb
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (standardGaussian : Measure ℝ) (Iic 0))).comp h
  change Tendsto (fun n => (normalizedPoisson n : Measure ℝ).real (Iic 0)) atTop
    (𝓝 ((gaussianReal 0 1).real (Iic 0))) at ht
  rw [standardGaussian_half] at ht
  have hdirac : cdf (Measure.dirac (1 : ℝ)) 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hv : Tendsto (fun n => (1 : ℝ) - (normalizedPoisson n : Measure ℝ).real (Iic 0))
      atTop (𝓝 ((1 : ℝ) - 1 / 2)) := tendsto_const_nhds.sub ht
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [hdirac, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (cdf_le_one _ _))]
  rw [cdf_eq_real, measureReal_def, measureReal_def, normalizedPoisson_Iic n hn]

theorem OMA.solution : type_of% @OMA.S_mo_196438.main := by
  refine ⟨?_, dirac_compoundPoisson_limit⟩
  intro μ ν _ _ n hn hconv h2
  have hcoupling : ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = compoundPoisson n ν ∧
      Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) γ ∧
      (∫ z, (z.1 - z.2) ^ 2 ∂γ) ≤ quadraticError μ n := by
    rw [← hconv] at h2 ⊢
    exact quadratic_coupling ν n hn h2
  refine ⟨hcoupling, ?_⟩
  obtain ⟨γ, hγ, hμ, hξ, hi, hB⟩ := hcoupling
  intro L _ hL x h hh
  exact cdf_smoothing μ (compoundPoisson n ν) γ hμ hξ hi _ hB L hL x h hh
