import OMAStatements.S_mo_337132
open OMA.S_mo_337132
open MeasureTheory Filter Set Topology

namespace ShiftExample

abbrev X := ℕ → ℕ

noncomputable instance : MetricSpace X := PiNat.metricSpace

def coord (z : ℤ) : ℕ := Equiv.intEquivNat z

def reindex (z : ℤ) : ℕ ≃ ℕ :=
  (Equiv.intEquivNat.symm.trans (Equiv.addRight z)).trans Equiv.intEquivNat

def shift (z : ℤ) : X ≃ₜ X where
  toEquiv :=
    { toFun := fun x i => x (reindex z i)
      invFun := fun x i => x ((reindex z).symm i)
      left_inv := fun x => funext fun i => congrArg x ((reindex z).apply_symm_apply i)
      right_inv := fun x => funext fun i => congrArg x ((reindex z).symm_apply_apply i) }
  continuous_toFun := continuous_pi fun i => continuous_apply (reindex z i)
  continuous_invFun := continuous_pi fun i => continuous_apply ((reindex z).symm i)

lemma shift_apply (z : ℤ) (x : X) (i : ℕ) :
    shift z x i = x (coord (Equiv.intEquivNat.symm i + z)) := by
  rfl

def shifts : Multiplicative ℤ →* (X ≃ₜ X) where
  toFun z := shift z.toAdd
  map_one' := by
    ext x i
    simp [shift_apply, coord]
  map_mul' := by
    intro a b
    ext x i
    simp [Homeomorph.mul_apply, shift_apply, coord, add_assoc]

abbrev T := shift 1

lemma shift_zpow (z : ℤ) : T ^ z = shift z := by
  have h := (shifts.map_zpow (Multiplicative.ofAdd (1 : ℤ)) z).symm
  simpa [shifts] using h

lemma iterate_apply (x : X) (n : ℕ) (i : ℕ) :
    (T : X → X)^[n] x i = shift (n : ℤ) x i := by
  induction n generalizing i with
  | zero => simp [shift_apply, coord]
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift_apply, ih, shift_apply]
    simp [shift_apply, coord, add_comm, add_assoc]

lemma expansive : IsExpansive T := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro x y h
  funext i
  have hh := h (Equiv.intEquivNat.symm i - Equiv.intEquivNat.symm 0)
  rw [shift_zpow] at hh
  have he (z : ℤ) (u v : X) (hd : dist (shift z u) (shift z v) ≤ 1/2) :
      shift z u 0 = shift z v 0 := by
    apply PiNat.apply_eq_of_dist_lt (n := 0) _ (Nat.le_refl 0)
    exact lt_of_le_of_lt hd (by norm_num)
  simpa [shift_apply, coord, add_comm] using he _ _ _ hh

lemma noncompact : ¬ CompactSpace X := by
  intro h
  have hc : IsCompact (Set.univ : Set X) := isCompact_univ
  have hv : (fun x : X => x 0) '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr fun n => ⟨fun _ => n, rfl⟩
  have hh := hc.image (continuous_apply 0)
  rw [hv] at hh
  have := isCompact_iff_finite.mp hh
  exact Set.infinite_univ this

noncomputable def law (k : ℕ) : PMF ℕ :=
  PMF.uniformOfFinset (Finset.Icc 1 (2 ^ k)) (Finset.nonempty_iff_ne_empty.mpr (by
    intro h
    have hm : 1 ∈ Finset.Icc 1 (2 ^ k) :=
      Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ (by decide)⟩
    simp [h] at hm))

noncomputable def prodLaw (k : ℕ) : Measure X :=
  Measure.infinitePi (fun _ : ℕ => (law k).toMeasure)

instance (k : ℕ) : IsProbabilityMeasure (prodLaw k) := by
  unfold prodLaw
  infer_instance

lemma law_atom (k a : ℕ) (ha : a ∈ Finset.Icc 1 (2 ^ k)) :
    (law k).toMeasure {a} = ((2 ^ k : ℕ) : ENNReal)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  unfold law
  rw [PMF.uniformOfFinset_apply, if_pos ha, Nat.card_Icc]
  simp

lemma prod_invariant (k : ℕ) : Measure.map T (prodLaw k) = prodLaw k := by
  let μ : ℕ → Measure ℕ := fun _ => (law k).toMeasure
  change Measure.map T (Measure.infinitePi μ) = Measure.infinitePi μ
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let e := reindex 1
  let u : ℕ → Set ℕ := fun i => t (e.symm i)
  have he : T ⁻¹' ((↑s : Set ℕ).pi t) = (↑(s.map e.toEmbedding) : Set ℕ).pi u := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    constructor
    · intro hx i hi
      obtain ⟨j, hj, rfl⟩ := hi
      change x (e j) ∈ t (e.symm (e j))
      rw [e.symm_apply_apply]
      exact hx j hj
    · intro hx i hi
      have hh := hx (e i) ⟨i, hi, rfl⟩
      change x (e i) ∈ t (e.symm (e i)) at hh
      rwa [e.symm_apply_apply] at hh
  rw [Measure.map_apply T.continuous.measurable (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    he, Measure.infinitePi_pi μ (fun i _ => ht (e.symm i)), Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  change (law k).toMeasure (t (e.symm (e i))) = (law k).toMeasure (t i)
  rw [e.symm_apply_apply]

def origin : X := fun _ => 0

noncomputable def atom : ProbabilityMeasure X :=
  ⟨Measure.dirac origin, inferInstance⟩

noncomputable def weight (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

lemma weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  unfold weight
  positivity

lemma weight_le (k : ℕ) : weight k ≤ 1 := by
  unfold weight
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) k]

noncomputable def mixture (k : ℕ) : ProbabilityMeasure X where
  val := ENNReal.ofReal (1 - weight k) • Measure.dirac origin +
    ENNReal.ofReal (weight k) • prodLaw (k+1)
  property := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (weight_le k)) (weight_nonneg k)]
    simp⟩

lemma atom_invariant : MeasurePreserving T (atom : Measure X) (atom : Measure X) := by
  refine ⟨T.continuous.measurable, ?_⟩
  change Measure.map T (Measure.dirac origin) = Measure.dirac origin
  exact Measure.map_dirac (f := (T : X → X)) origin

lemma mixture_invariant (k : ℕ) :
    MeasurePreserving T (mixture k : Measure X) (mixture k : Measure X) := by
  refine ⟨T.continuous.measurable, ?_⟩
  change Measure.map T (_ • Measure.dirac origin + _ • prodLaw (k+1)) = _
  rw [Measure.map_add _ _ T.continuous.measurable, Measure.map_smul, Measure.map_smul,
    (show Measure.map T (Measure.dirac origin) = Measure.dirac origin from atom_invariant.map_eq),
    prod_invariant]
  rfl

lemma mixture_tendsto : Tendsto mixture atTop (𝓝 atom) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hw : Tendsto weight atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [(tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) b] with i hi
    linarith
  have hsmall : Tendsto (fun k => weight k * ∫ x, f x ∂prodLaw (k+1)) atTop (𝓝 0) := by
    have hbound (k : ℕ) : ‖∫ x, f x ∂prodLaw (k+1)‖ ≤ ‖f‖ := by
      simpa using
        (norm_integral_le_of_norm_le_const
          (μ := prodLaw (k+1)) (Eventually.of_forall f.norm_coe_le_norm))
    have hh : Tendsto (fun k => weight k * ‖f‖) atTop (𝓝 0) := by
      simpa using hw.mul_const ‖f‖
    apply squeeze_zero_norm (fun k => ?_) hh
    rw [norm_mul, Real.norm_of_nonneg (weight_nonneg k)]
    exact mul_le_mul_of_nonneg_left (hbound k) (weight_nonneg k)
  have htotal := (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul_const
    (∫ x, f x ∂Measure.dirac origin)).add hsmall
  change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.dirac origin))
  simp only [sub_zero, one_mul, add_zero] at htotal
  convert htotal using 1
  funext k
  change (∫ x, f x ∂(_ • Measure.dirac origin + _ • prodLaw (k+1))) = _
  rw [integral_add_measure ((f.integrable (Measure.dirac origin)).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable (prodLaw (k+1))).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (weight_nonneg k),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (weight_le k))]
  rfl

lemma atom_entropy : ksEntropy T (atom : Measure X) = 0 := by
  have H (m : ℕ) (P : X → Fin m) (hP : Measurable P) :
      partitionEntropyRate T (atom : Measure X) P = 0 := by
    have h (n : ℕ) : partitionEntropy (atom : Measure X) (joinPartition T P n) = 0 := by
      have hm : Measurable (joinPartition T P n) :=
        measurable_pi_lambda _ fun j => hP.comp (T.continuous.iterate j.val).measurable
      unfold partitionEntropy
      apply Finset.sum_eq_zero
      intro a _
      change Real.negMulLog ((Measure.dirac origin).real (joinPartition T P n ⁻¹' {a})) = 0
      rw [Measure.real, Measure.dirac_apply' _ (hm (measurableSet_singleton a))]
      by_cases ha : origin ∈ joinPartition T P n ⁻¹' {a}
      · simp [Set.indicator_of_mem ha, Real.negMulLog]
      · simp [Set.indicator_of_notMem ha, Real.negMulLog]
    simp [partitionEntropyRate, h]
  unfold ksEntropy
  exact le_antisymm (iSup_le fun m => iSup_le fun P => iSup_le fun hP => (H m P hP).le) bot_le

def partition (q : ℕ) (x : X) : Fin (q+1) :=
  if h : x 0 ≤ q then ⟨x 0, Nat.lt_succ_of_le h⟩ else 0

def index (n : ℕ) : Fin n ↪ ℕ where
  toFun j := coord (Equiv.intEquivNat.symm 0 + (j.val : ℤ))
  inj' := by
    intro i j h
    apply Fin.ext
    have hh := Equiv.intEquivNat.injective h
    omega

def positiveWord (q n : ℕ) : (Fin n → Fin q) ↪ (Fin n → Fin (q+1)) where
  toFun a j := (a j).succ
  inj' := by
    intro a b h
    funext j
    exact Fin.succ_inj.mp (congrFun h j)

lemma word_cylinder (q n : ℕ) (a : Fin n → Fin q) :
    joinPartition T (partition q) n ⁻¹' {positiveWord q n a} =
      (↑(Finset.univ.map (index n)) : Set ℕ).pi
        (fun i => {if h : ∃ j, index n j = i then ((a (Classical.choose h)).val + 1) else 0}) := by
  classical
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
    Finset.mem_univ, true_and]
  have hi (j : Fin n) : (if h : ∃ l, index n l = index n j then
      (a (Classical.choose h)).val + 1 else 0) = (a j).val + 1 := by
    have he : ∃ l, index n l = index n j := ⟨j, rfl⟩
    rw [dif_pos he, (index n).injective (Classical.choose_spec he)]
  have hj (j : Fin n) :
      joinPartition T (partition q) n x j = (a j).succ ↔ x (index n j) = (a j).val + 1 := by
    change partition q ((T : X → X)^[j.val] x) = _ ↔ _
    have hcoord : (T : X → X)^[j.val] x 0 = x (index n j) :=
      (congrArg (fun y : X => y 0) (funext (iterate_apply x j.val))).trans (shift_apply _ _ _)
    change (fun y : ℕ => if h : y ≤ q then (⟨y, Nat.lt_succ_of_le h⟩ : Fin (q+1))
      else 0) ((T : X → X)^[j.val] x 0) = _ ↔ _
    rw [hcoord]
    change (if h : x (index n j) ≤ q then
      (⟨x (index n j), Nat.lt_succ_of_le h⟩ : Fin (q+1)) else 0) = _ ↔ _
    split <;> rename_i hh
    · exact Fin.ext_iff
    · have hpos : (0 : Fin (q+1)) ≠ (a j).succ := by
        intro hh
        have hval := congrArg Fin.val hh
        simp at hval
      have hbad : x (index n j) ≠ (a j).val + 1 := by
        have := (a j).isLt
        omega
      simp [hpos, hbad]
  constructor
  · intro h i hi'
    obtain ⟨j, rfl⟩ := hi'
    rw [hi]
    exact (hj j).mp (congrFun h j)
  · intro h
    funext j
    apply (hj j).mpr
    have hh := h (index n j) ⟨j, rfl⟩
    rwa [hi] at hh

lemma prod_word (k n : ℕ) (a : Fin n → Fin (2 ^ k)) :
    prodLaw k (joinPartition T (partition (2 ^ k)) n ⁻¹' {positiveWord _ n a}) =
      (((2 ^ k : ℕ) : ENNReal)⁻¹) ^ n := by
  classical
  rw [word_cylinder]
  unfold prodLaw
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _), Finset.prod_map]
  trans ∏ _j : Fin n, (((2 ^ k : ℕ) : ENNReal)⁻¹)
  · apply Finset.prod_congr rfl
    intro j _
    have he : ∃ l, index n l = index n j := ⟨j, rfl⟩
    have hchoose : Classical.choose he = j := (index n).injective (Classical.choose_spec he)
    exact (law_atom k _ (by
      simp only [Finset.mem_Icc, dif_pos he, hchoose]
      have := (a j).isLt
      omega))
  · simp

lemma mixture_word (k n : ℕ) (hn : 0 < n) (a : Fin n → Fin (2 ^ (k+1))) :
    (mixture k : Measure X).real
      (joinPartition T (partition (2 ^ (k+1))) n ⁻¹' {positiveWord _ n a}) =
      weight k * (((2 ^ (k+1) : ℕ) : ℝ)⁻¹) ^ n := by
  have hm : Measurable (joinPartition T (partition (2 ^ (k+1))) n) :=
    measurable_pi_lambda _ fun j =>
      (measurable_of_countable (fun y : ℕ => partition (2 ^ (k+1)) (fun _ => y))).comp
        ((continuous_apply 0).comp (T.continuous.iterate j.val)).measurable
  have ho : origin ∉ joinPartition T (partition (2 ^ (k+1))) n ⁻¹' {positiveWord _ n a} := by
    intro h
    have hh := congrFun (Set.mem_singleton_iff.mp h) ⟨0, hn⟩
    have hv := congrArg Fin.val hh
    change (partition (2 ^ (k+1)) origin).val = (a ⟨0, hn⟩).val + 1 at hv
    simp [partition, origin] at hv
  change ENNReal.toReal ((_ • Measure.dirac origin + _ • prodLaw (k+1)) _) = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hm (measurableSet_singleton _)),
    Set.indicator_of_notMem ho, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, prod_word]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (weight_nonneg k)]

lemma entropy_bound (k n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log 2 ≤
      partitionEntropy (mixture k : Measure X) (joinPartition T (partition (2 ^ (k+1))) n) := by
  classical
  let q : ℕ := 2 ^ (k+1)
  let Q : ℝ := q
  have hQ : 0 < Q := by dsimp [Q, q]; positivity
  have hw : 0 < weight k := by unfold weight; positivity
  have hlog : Real.log Q = ((k : ℝ) + 1) * Real.log 2 := by
    simp [Q, q, Real.log_pow]
  have hwlog : weight k * Real.log Q = Real.log 2 := by
    rw [hlog, weight, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hterm : Q⁻¹ ^ n * ((n : ℝ) * Real.log 2) ≤
      Real.negMulLog (weight k * Q⁻¹ ^ n) := by
    rw [Real.negMulLog, Real.log_mul hw.ne' (by positivity), Real.log_pow, Real.log_inv]
    have hl := Real.log_nonpos hw.le (weight_le k)
    have h₁ : 0 ≤ -(weight k * Q⁻¹ ^ n) * Real.log (weight k) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hl
    calc
      _ = weight k * Q⁻¹ ^ n * ((n : ℝ) * Real.log Q) := by rw [← hwlog]; ring
      _ ≤ _ := by linarith only [h₁]
  let e := positiveWord q n
  let F : (Fin n → Fin (q+1)) → ℝ := fun a =>
    Real.negMulLog ((mixture k : Measure X).real (joinPartition T (partition q) n ⁻¹' {a}))
  change _ ≤ ∑ a, F a
  calc
    _ = ∑ _a : Fin n → Fin q, Q⁻¹ ^ n * ((n : ℝ) * Real.log 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ.ne', one_pow, one_mul]
    _ ≤ ∑ a : Fin n → Fin q, F (e a) := by
      apply Finset.sum_le_sum
      intro a _
      change _ ≤ Real.negMulLog ((mixture k : Measure X).real
        (joinPartition T (partition (2 ^ (k+1))) n ⁻¹' {positiveWord _ n a}))
      rw [mixture_word k n hn a]
      exact hterm
    _ = ∑ a ∈ Finset.univ.map e, F a := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => by
      apply Real.negMulLog_nonneg ENNReal.toReal_nonneg
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using
        (prob_le_one (μ := (mixture k : Measure X)) (s := joinPartition T (partition q) n ⁻¹' {a}))))

lemma entropy_positive (k : ℕ) :
    ENNReal.ofReal (Real.log 2) ≤ ksEntropy T (mixture k : Measure X) := by
  have hm : Measurable (partition (2 ^ (k+1))) :=
    (measurable_of_countable (fun y : ℕ => partition (2 ^ (k+1)) (fun _ => y))).comp
      (continuous_apply 0).measurable
  refine le_trans ?_ (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hm le_rfl)))
  unfold partitionEntropyRate
  refine Filter.le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
  rw [mul_comm]
  exact entropy_bound k n hn

lemma failure : ¬ UpperSemicontinuousOn
    (fun μ : ProbabilityMeasure X => ksEntropy T (μ : Measure X))
    {μ : ProbabilityMeasure X | MeasurePreserving T (μ : Measure X) (μ : Measure X)} := by
  intro h
  have hh := h atom atom_invariant
  have hp : ksEntropy T (atom : Measure X) < ENNReal.ofReal (Real.log 2) := by
    rw [atom_entropy]
    exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))
  have he := hh _ hp
  have ht : Tendsto mixture atTop (𝓝[{μ : ProbabilityMeasure X |
      MeasurePreserving T (μ : Measure X) (μ : Measure X)}] atom) :=
    tendsto_nhdsWithin_iff.mpr ⟨mixture_tendsto, Eventually.of_forall mixture_invariant⟩
  have hf := ht.eventually he
  obtain ⟨k, hk⟩ := hf.exists
  exact (not_lt_of_ge (entropy_positive k)) hk

end ShiftExample

open ShiftExample in
theorem OMA.solution : type_of% @OMA.S_mo_337132.main := by
  exact ⟨X, PiNat.metricSpace, PiNat.completeSpace, inferInstance, inferInstance, inferInstance,
    T, noncompact, expansive, failure⟩
