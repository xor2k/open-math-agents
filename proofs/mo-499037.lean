import OMAStatements.S_mo_499037

/-!
The capped offspring law and the qualifying-chain argument come from DDDOH's
construction for MathOverflow question 499037 in statement PR 177452.
-/

open Set MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace OMA.Mo499037Proof

open S_mo_499037

private theorem geomWeight_nonneg (j : ℕ) : 0 ≤ geomWeight j := by
  unfold geomWeight
  positivity

private theorem offspringLaw_apply (cap : ℕ) (s : Set ℕ) :
    offspringLaw cap s = ENNReal.ofReal (∑' j, ((offspring cap) ⁻¹' s).indicator geomWeight j) := by
  classical
  have hs : MeasurableSet s := .of_discrete
  have hnonneg : ∀ j, 0 ≤ ((offspring cap) ⁻¹' s).indicator geomWeight j :=
    fun j => indicator_nonneg (fun _ _ => geomWeight_nonneg _) _
  have hsum : Summable (((offspring cap) ⁻¹' s).indicator geomWeight) :=
    (summable_geometric_two.mul_right (1 / 2)).indicator _
  rw [offspringLaw, Measure.sum_apply _ hs, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  apply tsum_congr
  intro j
  by_cases hj : offspring cap j ∈ s <;>
    simp [Measure.smul_apply, Set.indicator, hj]

local instance offspringProbability (cap : ℕ) : IsProbabilityMeasure (offspringLaw cap) where
  measure_univ := by
    rw [offspringLaw_apply]
    simp only [preimage_univ, indicator_univ, geomWeight, tsum_mul_right, tsum_geometric_two]
    norm_num

private theorem offspringLaw_tail (cap cutoff : ℕ) :
    (offspringLaw cap).real (Ici cutoff) = offspringTail cap cutoff := by
  rw [Measure.real, offspringLaw_apply, ENNReal.toReal_ofReal]
  · unfold offspringTail
    apply tsum_congr
    intro j
    by_cases hj : cutoff ≤ offspring cap j <;> simp [Set.indicator, hj]
  · exact tsum_nonneg fun j => indicator_nonneg (fun _ _ => geomWeight_nonneg _) j

private theorem offspringLaw_power (cap a : ℕ) :
    (offspringLaw cap).real (Ici (2 ^ (4 * a))) =
      if 2 ^ (4 * a) ≤ cap then (1 / 2 : ℝ) ^ a else 0 := by
  rw [offspringLaw_tail]
  unfold offspringTail offspring
  simp only [Nat.le_min, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  by_cases h : 2 ^ (4 * a) ≤ cap
  · simp only [h, true_and, if_true]
    have heq (j : ℕ) : (4 * a ≤ 4 * j) ↔ (a ≤ j) := by omega
    have hmul (j : ℕ) := ite_mul (a ≤ j) ((1 / 2 : ℝ) ^ j) 0 (1 / 2)
    simp only [zero_mul] at hmul
    simp_rw [heq, geomWeight, ← hmul]
    rw [tsum_mul_right]
    simp only [one_div, tsum_geometric_inv_two_ge]
    ring
  · simp [h]

private theorem half_pow_tendsto : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem offspring_tight (ε : ℝ) (hε : 0 < ε) :
    ∃ cutoff : ℕ, ∀ cap j : ℕ, cutoff ≤ j → (offspringLaw cap).real (Ici j) < ε := by
  obtain ⟨a, ha⟩ := ((tendsto_order.1 half_pow_tendsto).2 ε hε).exists
  refine ⟨2 ^ (4 * a), fun cap j hj => lt_of_le_of_lt (measureReal_mono (Ici_subset_Ici.2 hj)) ?_⟩
  rw [offspringLaw_power]
  split_ifs <;> assumption

local instance lifetimeProbability : IsProbabilityMeasure lifetime where
  measure_univ := by
    rw [lifetime, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

private theorem lifetime_Ioc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : lifetime.real (Ioc 0 s) = s := by
  rw [Measure.real, lifetime, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2), Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hs.1]

local instance sampleProbability (cap k d : ℕ) : IsProbabilityMeasure (sampleLaw cap k d) := by
  induction d generalizing k with
  | zero =>
    change IsProbabilityMeasure ((offspringLaw cap).prod lifetime)
    infer_instance
  | succ d ih =>
    let : IsProbabilityMeasure (sampleLaw cap (k + 1) d) := ih (k + 1)
    change IsProbabilityMeasure (((offspringLaw cap).prod lifetime).prod
      (Measure.pi fun _ : Fin (quota k) => sampleLaw cap (k + 1) d))
    infer_instance

private theorem goodNode_measurable (k : ℕ) : MeasurableSet (goodNode k) :=
  MeasurableSet.of_discrete.prod measurableSet_Ioc

private theorem qualify_nonneg (k : ℕ) : 0 ≤ qualify k := by
  unfold qualify timeBudget
  positivity

private theorem prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (s : Set α) (t : Set β) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private theorem goodNode_measure (cap k : ℕ) :
    ((offspringLaw cap).prod lifetime).real (goodNode k) =
      if quota k ≤ cap then qualify k else 0 := by
  have hb : timeBudget k ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold timeBudget; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  rw [goodNode, prod_real, lifetime_Ioc _ hb]
  unfold quota qualify
  rw [offspringLaw_power]
  split_ifs <;> simp

-- The event that every child fails is a product of the failure events.
private theorem exists_child {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (m : ℕ) {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {x : Fin m → α | ∃ i, x i ∈ s} ∧
    (Measure.pi fun _ : Fin m => μ).real {x | ∃ i, x i ∈ s} = 1 - (1 - μ.real s) ^ m := by
  classical
  let noChild : Set (Fin m → α) := univ.pi (fun _ => sᶜ)
  have hn : MeasurableSet noChild := MeasurableSet.pi countable_univ fun _ _ => hs.compl
  have he : {x : Fin m → α | ∃ i, x i ∈ s} = noChildᶜ := by
    ext x
    simp [noChild, Set.mem_pi]
  rw [he]
  refine ⟨hn.compl, ?_⟩
  rw [probReal_compl_eq_one_sub hn]
  congr 1
  simp only [noChild, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]
  change (μ.real sᶜ) ^ m = (1 - μ.real s) ^ m
  rw [probReal_compl_eq_one_sub hs]

private theorem goodSample_measure (cap k d : ℕ) :
    MeasurableSet (goodSample k d) ∧
      (sampleLaw cap k d).real (goodSample k d) = branchChance cap k d := by
  induction d generalizing k with
  | zero => exact ⟨goodNode_measurable k, goodNode_measure cap k⟩
  | succ d ih =>
    obtain ⟨hgood, hmeasure⟩ := ih (k + 1)
    obtain ⟨hchildren, hproduct⟩ := exists_child (sampleLaw cap (k + 1) d) (quota k) hgood
    refine ⟨(goodNode_measurable k).prod hchildren, ?_⟩
    change (((offspringLaw cap).prod lifetime).prod
      (Measure.pi fun _ : Fin (quota k) => sampleLaw cap (k + 1) d)).real
      (goodNode k ×ˢ {x | ∃ i, x i ∈ goodSample (k + 1) d}) = _
    rw [prod_real, goodNode_measure, hproduct, hmeasure, branchChance]
    split_ifs <;> simp

-- Bernoulli's inequality controls the probability that all children fail.
private theorem failure_le_half (m : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hm : 1 ≤ (m : ℝ) * p) : (1 - p) ^ m ≤ 1 / 2 := by
  have hlarge : 2 ≤ (1 + p) ^ m := by
    linarith [one_add_mul_le_pow (by linarith : -2 ≤ p) m]
  have hproduct : (1 - p) ^ m * (1 + p) ^ m ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hp₁) (by linarith)) ?_
    nlinarith [sq_nonneg p]
  have hle := mul_le_mul_of_nonneg_left hlarge (pow_nonneg (sub_nonneg.mpr hp₁) m)
  linarith

private theorem quota_mul_qualify (k : ℕ) :
    (quota k : ℝ) * (qualify (k + 1) / 2) = 2 ^ (2 * k + 2) := by
  have he : 4 * (k + 2) = (2 * k + 2) + (k + 1 + 2) + (k + 1 + 1) + 1 := by omega
  unfold quota qualify timeBudget
  push_cast
  rw [he, pow_add, pow_add, pow_add]
  simp only [one_div, inv_pow, pow_one]
  field_simp

private theorem branch_lower (cap k d : ℕ) (hcap : quota (k + d) ≤ cap) :
    qualify k / 2 ≤ branchChance cap k d := by
  induction d generalizing k with
  | zero =>
    rw [branchChance, if_pos (by simpa using hcap)]
    linarith [qualify_nonneg k]
  | succ d ih =>
    have hquota : quota k ≤ cap := by
      apply le_trans _ hcap
      change (2 : ℕ) ^ (4 * (k + 2)) ≤ 2 ^ (4 * (k + (d + 1) + 2))
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).2 (by omega)
    have hcap' : quota (k + 1 + d) ≤ cap := by
      rw [Nat.add_right_comm k 1 d, Nat.add_assoc]
      exact hcap
    let p := branchChance cap (k + 1) d
    have hchild : qualify (k + 1) / 2 ≤ p := ih (k + 1) hcap'
    have hp₀ : 0 ≤ p := (div_nonneg (qualify_nonneg _) (by norm_num)).trans hchild
    have hp₁ : p ≤ 1 := by
      change branchChance cap (k + 1) d ≤ 1
      rw [← (goodSample_measure cap (k + 1) d).2]
      exact measureReal_le_one
    have hm : 1 ≤ (quota k : ℝ) * p := calc
      1 ≤ (2 : ℝ) ^ (2 * k + 2) := one_le_pow₀ (by norm_num)
      _ = (quota k : ℝ) * (qualify (k + 1) / 2) := (quota_mul_qualify k).symm
      _ ≤ (quota k : ℝ) * p := mul_le_mul_of_nonneg_left hchild (Nat.cast_nonneg _)
    have hsuccess : (1 / 2 : ℝ) ≤ 1 - (1 - p) ^ quota k := by
      linarith [failure_le_half (quota k) hp₀ hp₁ hm]
    rw [branchChance, if_pos hquota]
    calc
      qualify k / 2 = qualify k * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsuccess (qualify_nonneg k)

private theorem edgeBudget_formula (k d : ℕ) :
    edgeBudget k d = (1 / 2 : ℝ) ^ k * (1 - (1 / 2) ^ d) := by
  induction d generalizing k with
  | zero => simp [edgeBudget]
  | succ d ih =>
    rw [edgeBudget, ih]
    unfold timeBudget
    simp only [pow_succ (1 / 2 : ℝ) k, pow_succ (1 / 2 : ℝ) d]
    ring

private theorem good_count (k d : ℕ) (x : Sample k d) (t : ℝ) (hx : x ∈ goodSample k d)
    (ht : edgeBudget k d < t) : d < recordedCount k d x t := by
  induction d generalizing k t with
  | zero =>
    have ht₀ : 0 < t := ht
    simp [recordedCount, ht₀]
  | succ d ih =>
    obtain ⟨⟨hquota, hlifetime⟩, i, hi⟩ := hx
    have hbudget : 0 ≤ edgeBudget k (d + 1) := by
      rw [edgeBudget_formula]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    have hrem : edgeBudget (k + 1) d < t - x.1.2 := by
      change timeBudget k + edgeBudget (k + 1) d < t at ht
      linarith [hlifetime.2]
    have hcount := ih (k + 1) (x.2 i) (t - x.1.2) hi hrem
    have hle : recordedCount (k + 1) d (x.2 i) (t - x.1.2) ≤
        ∑ j : Fin (quota k), if (j : ℕ) < x.1.1 then
          recordedCount (k + 1) d (x.2 j) (t - x.1.2) else 0 := by
      have h := Finset.single_le_sum (f := fun j : Fin (quota k) => if (j : ℕ) < x.1.1 then
        recordedCount (k + 1) d (x.2 j) (t - x.1.2) else 0)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa only [if_pos (i.isLt.trans_le hquota)] using h
    rw [recordedCount, if_pos (hbudget.trans_lt ht)]
    omega

private theorem recordedCount_measurable (k d : ℕ) :
    Measurable (fun x : Sample k d × ℝ => recordedCount k d x.1 x.2) := by
  induction d generalizing k with
  | zero =>
    change Measurable (fun x : (ℕ × ℝ) × ℝ => if 0 < x.2 then 1 else 0)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      measurable_const
  | succ d ih =>
    change Measurable (fun x : ((ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) d)) × ℝ =>
      if 0 < x.2 then 1 + ∑ i : Fin (quota k), if (i : ℕ) < x.1.1.1 then
        recordedCount (k + 1) d (x.1.2 i) (x.2 - x.1.1.2) else 0
      else 0)
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_const.add ?_) measurable_const
    refine Finset.measurable_sum _ fun i _ => ?_
    have hchild : Measurable (fun x : ((ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) d)) × ℝ =>
        x.1.2 i) := (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have htime : Measurable (fun x : ((ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) d)) × ℝ =>
        x.2 - x.1.1.2) := measurable_snd.sub (measurable_snd.comp (measurable_fst.comp measurable_fst))
    exact Measurable.ite
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      ((ih (k + 1)).comp (hchild.prodMk htime))
      measurable_const

private theorem count_lower (cap d : ℕ) (hcap : quota d ≤ cap) :
    MeasurableSet {x : Sample 0 d | d < recordedCount 0 d x 1} ∧
      (1 / 16 : ℝ) ≤ (sampleLaw cap 0 d).real {x | d < recordedCount 0 d x 1} := by
  have hmeas : Measurable (fun x : Sample 0 d => recordedCount 0 d x 1) :=
    (recordedCount_measurable 0 d).comp (measurable_id.prodMk measurable_const)
  refine ⟨measurableSet_lt measurable_const hmeas, ?_⟩
  have ht : edgeBudget 0 d < 1 := by
    rw [edgeBudget_formula, pow_zero, one_mul]
    linarith [show 0 < (1 / 2 : ℝ) ^ d by positivity]
  calc
    (1 / 16 : ℝ) = qualify 0 / 2 := by norm_num [qualify, timeBudget]
    _ ≤ branchChance cap 0 d := branch_lower cap 0 d (by simpa using hcap)
    _ = (sampleLaw cap 0 d).real (goodSample 0 d) := (goodSample_measure cap 0 d).2.symm
    _ ≤ _ := measureReal_mono (fun x hx => good_count 0 d x 1 hx ht)

local instance lifetimePathProbability (d : ℕ) : IsProbabilityMeasure (lifetimePath d) := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => lifetime))
  infer_instance

private theorem lifetime_exp_bound (a : ℝ) (ha : 0 < a) :
    (∫ x, Real.exp (-a * x) ∂lifetime) ≤ 1 / a := by
  change (∫ x in Ioc (0 : ℝ) 1, Real.exp (-a * x)) ≤ _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (-a * y) / (-a)) (Real.exp (-a * x)) x := by
    have h := ((((hasDerivAt_id x).const_mul (-a)).exp).div_const (-a))
    simpa [ha.ne'] using h
  have hcont : Continuous (fun x : ℝ => Real.exp (-a * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, Real.exp_zero, div_neg]
  linarith [(div_nonneg (Real.exp_pos (-a)).le ha.le)]

-- On a quick path the exponential of the remaining time is at least one.
private theorem quickPath_bound (a : ℝ) (ha : 0 < a) (d : ℕ) (T : ℝ) :
    (lifetimePath d).real (quickPath d T) ≤ Real.exp (a * T) * (1 / a) ^ d := by
  let f (x : ℝ) := Real.exp (-a * x)
  have hfcont : Continuous f := by unfold f; fun_prop
  have hf : Integrable f lifetime := hfcont.integrableOn_Ioc
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ i, f (x i)) (lifetimePath d) :=
    Integrable.fintype_prod (fun _ => hf)
  have hmeas : MeasurableSet (quickPath d T) :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have hpoint : (quickPath d T).indicator (fun _ => (1 : ℝ)) ≤
      fun x => Real.exp (a * T) * ∏ i, f (x i) := by
    intro x
    by_cases hx : x ∈ quickPath d T
    · rw [indicator_of_mem hx]
      have hsum : (∑ i, x i) ≤ T := hx
      have hexp : (∏ i : Fin d, f (x i)) = Real.exp (-a * ∑ i, x i) := by
        simp only [Finset.mul_sum, Real.exp_sum, f]
      change (1 : ℝ) ≤ Real.exp (a * T) * ∏ i, f (x i)
      rw [hexp, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_monotone (by linarith [mul_le_mul_of_nonneg_left hsum ha.le])
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
  calc
    (lifetimePath d).real (quickPath d T) =
        ∫ x, (quickPath d T).indicator (fun _ => (1 : ℝ)) x ∂lifetimePath d :=
      (integral_indicator_one hmeas).symm
    _ ≤ ∫ x : Fin d → ℝ, Real.exp (a * T) * ∏ i, f (x i) ∂lifetimePath d :=
      integral_mono ((integrable_const 1).indicator hmeas) (hprod.const_mul _) hpoint
    _ = Real.exp (a * T) * (∫ x, f x ∂lifetime) ^ d := by
      rw [integral_const_mul]
      change _ * (∫ x : Fin d → ℝ, ∏ i, f (x i) ∂Measure.pi (fun _ => lifetime)) = _
      rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (lifetime_exp_bound a ha) d)
      (Real.exp_pos _).le

private theorem generation_le (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (cap depth : ℕ) (hc : 0 < cap) (T : ℝ)
    (event : (Fin depth → Fin cap) → Set Ω)
    (hevent : ∀ path, μ.real (event path) ≤ (lifetimePath depth).real (quickPath depth T)) :
    μ.real (⋃ path, event path) ≤ generationBound cap T depth := by
  have hc' : 0 < (cap : ℝ) := by exact_mod_cast hc
  have hbound := quickPath_bound (2 * (cap : ℝ)) (by positivity) depth T
  have hcancel : (cap : ℝ) * (1 / (2 * (cap : ℝ))) = 1 / 2 := by
    field_simp
  calc
    μ.real (⋃ path, event path) ≤ ∑ path, μ.real (event path) := measureReal_iUnion_fintype_le event
    _ ≤ ∑ _ : Fin depth → Fin cap, Real.exp (2 * (cap : ℝ) * T) * (1 / (2 * (cap : ℝ))) ^ depth :=
      Finset.sum_le_sum (fun path _ => (hevent path).trans hbound)
    _ = generationBound cap T depth := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, generationBound]
      rw [mul_left_comm, ← mul_pow, hcancel]

private theorem generation_tendsto (cap : ℕ) (T : ℝ) :
    Tendsto (generationBound cap T) atTop (𝓝 0) := by
  change Tendsto (fun n => Real.exp (2 * (cap : ℝ) * T) * (1 / 2) ^ n) atTop (𝓝 0)
  simpa only [mul_zero] using half_pow_tendsto.const_mul (Real.exp (2 * (cap : ℝ) * T))

end OMA.Mo499037Proof

open OMA.Mo499037Proof in
theorem OMA.solution : type_of% @OMA.S_mo_499037.main := by
  refine ⟨offspringProbability, offspringLaw_tail, offspring_tight, ⟨lifetimeProbability, lifetime_Ioc⟩,
    ?_, count_lower, generation_le, generation_tendsto⟩
  · intro cap k d
    exact ⟨sampleProbability cap k d, goodSample_measure cap k d⟩
