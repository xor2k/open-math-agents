import OMAStatements.S_mo_468905
import Mathlib.MeasureTheory.Measure.Portmanteau

open OMA.S_mo_468905
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open scoped ENNReal Topology

namespace MO468905

variable {X : Type*} [MetricSpace X]

noncomputable def radius (i : ℕ) : ℝ := (1 / 2) ^ i

lemma radius_pos (i : ℕ) : 0 < radius i := by
  unfold radius
  positivity

lemma radius_small {δ : ℝ} (hδ : 0 < δ) : ∃ i, radius i < δ := by
  have ht : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (ht.eventually (gt_mem_nhds hδ)).exists

def cover (d : ℕ → X) (r : ℝ) (j : ℕ) : Set X :=
  ⋃ i : Fin (j + 1), Metric.ball (d i) r

def closedCover (d : ℕ → X) (r : ℝ) (j : ℕ) : Set X :=
  ⋃ i : Fin (j + 1), Metric.closedBall (d i) r

lemma cover_open (d : ℕ → X) (r : ℝ) (j : ℕ) : IsOpen (cover d r j) :=
  isOpen_iUnion fun _ => Metric.isOpen_ball

lemma closedCover_closed (d : ℕ → X) (r : ℝ) (j : ℕ) :
    IsClosed (closedCover d r j) :=
  isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall

lemma cover_subset (d : ℕ → X) (r : ℝ) (j : ℕ) :
    cover d r j ⊆ closedCover d r j := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩

lemma cover_mono (d : ℕ → X) (r : ℝ) : Monotone (cover d r) := by
  intro j k hjk x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨i, by omega⟩, hi⟩

lemma cover_univ (d : ℕ → X) (hd : DenseRange d) {r : ℝ} (hr : 0 < r) :
    (⋃ j, cover d r j) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd x r hr
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨j, by omega⟩, hj⟩⟩

def body (d : ℕ → X) (c : ℕ → ℕ) : Set X :=
  ⋂ i, closedCover d (radius i) (c i)

lemma body_closed (d : ℕ → X) (c : ℕ → ℕ) : IsClosed (body d c) :=
  isClosed_iInter fun _ => closedCover_closed _ _ _

lemma closedCover_net (d : ℕ → X) {r δ : ℝ} (h : r < δ) (k : ℕ) :
    closedCover d r k ⊆ ⋃ y ∈ range (fun i : Fin (k + 1) => d i), Metric.ball y δ := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨d i, mem_iUnion.mpr
    ⟨mem_range_self i, lt_of_le_of_lt (Metric.mem_closedBall.mp hi) h⟩⟩

def compactBody [CompleteSpace X] (d : ℕ → X) (c : ℕ → ℕ) : NonemptyCompacts X := by
  refine ⟨⟨body d c, isCompact_iff_totallyBounded_isComplete.mpr
    ⟨Metric.totallyBounded_iff.mpr ?_, (body_closed d c).isComplete⟩⟩, ?_⟩
  · intro δ hδ
    obtain ⟨i, hi⟩ := radius_small hδ
    exact ⟨_, finite_range _, (iInter_subset _ i).trans (closedCover_net d hi _)⟩
  · refine ⟨d 0, mem_iInter.mpr fun i => mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩⟩
    exact Metric.mem_closedBall.mpr (by simpa using (radius_pos i).le)

def finiteBody (d : ℕ → X) (m : ℕ) (c : Fin (m + 1) → ℕ) : Set X :=
  ⋂ i : Fin (m + 1), closedCover d (radius i) (c i)

lemma body_subset_open [CompleteSpace X] (d : ℕ → X) (c : ℕ → ℕ)
    {U : Set X} (hU : IsOpen U) :
    body d c ⊆ U ↔ ∃ m, finiteBody d m (fun i => c i) ⊆ U := by
  classical
  constructor
  · intro h
    by_contra hn
    have he (m : ℕ) : ∃ x ∈ finiteBody d m (fun i => c i), x ∉ U :=
      not_subset.mp (fun hm => hn ⟨m, hm⟩)
    choose x hx hxU using he
    have ht : TotallyBounded (range x) := by
      apply Metric.totallyBounded_iff.mpr
      intro δ hδ
      obtain ⟨i, hi⟩ := radius_small hδ
      let S : Set X := range (fun j : Fin (c i + 1) => d j)
      let T : Set X := range (fun j : Fin i => x j)
      refine ⟨S ∪ T, (finite_range _).union (finite_range _), ?_⟩
      rintro _ ⟨m, rfl⟩
      by_cases hm : i ≤ m
      · have hm' : x m ∈ closedCover d (radius i) (c i) :=
          mem_iInter.mp (hx m) ⟨i, by omega⟩
        obtain ⟨y, hy⟩ := mem_iUnion.mp (closedCover_net d hi _ hm')
        obtain ⟨hyS, hyx⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Or.inl hyS, hyx⟩⟩
      · have hm' : x m ∈ T := ⟨⟨m, by omega⟩, rfl⟩
        exact mem_iUnion.mpr ⟨x m, mem_iUnion.mpr
          ⟨Or.inr hm', Metric.mem_ball_self hδ⟩⟩
    have hc : IsCompact (closure (range x)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure, isClosed_closure.isComplete⟩
    obtain ⟨a, _, φ, hφ, hl⟩ := hc.isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall fun m => subset_closure (mem_range_self m))
    have ha : a ∈ body d c := by
      apply mem_iInter.mpr
      intro i
      apply (closedCover_closed d (radius i) (c i)).mem_of_tendsto hl
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with m hm
      exact mem_iInter.mp (hx (φ m)) ⟨i, by omega⟩
    exact (hU.isClosed_compl.mem_of_tendsto hl
      (Eventually.of_forall fun m => hxU (φ m))) (h ha)
  · rintro ⟨m, hm⟩ x hx
    exact hm (mem_iInter.mpr fun i => mem_iInter.mp hx i.val)

end MO468905

namespace MO468905

variable {X Ω : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace Ω]

lemma measurable_compactBody (d : ℕ → X) (c : ℕ → Ω → ℕ)
    (hc : ∀ i, Measurable (c i)) :
    @Measurable _ _ _ (borel (NonemptyCompacts X)) (fun ω => compactBody d (fun i => c i ω)) := by
  classical
  have hup (U : Set X) (hU : IsOpen U) :
      MeasurableSet {ω | body d (fun i => c i ω) ⊆ U} := by
    have he : {ω | body d (fun i => c i ω) ⊆ U} =
        ⋃ m : ℕ, {ω | finiteBody d m (fun i => c i ω) ⊆ U} := by
      ext ω
      simpa only [mem_setOf_eq, mem_iUnion] using
        (body_subset_open d (fun i => c i ω) hU)
    rw [he]
    apply MeasurableSet.iUnion
    intro m
    let f : Ω → Fin (m + 1) → ℕ := fun ω i => c i ω
    have hf : Measurable f := measurable_pi_lambda f fun i => hc i
    exact hf ((to_countable {p : Fin (m + 1) → ℕ | finiteBody d m p ⊆ U}).measurableSet)
  have hlo (U : Set X) (hU : IsOpen U) :
      MeasurableSet {ω | (body d (fun i => c i ω) ∩ U).Nonempty} := by
    let F (j : ℕ) : Set X := ⋂ y : ↥(Uᶜ : Set X), {x | radius j ≤ dist (y : X) x}
    have hF (j : ℕ) : IsClosed (F j) :=
      isClosed_iInter fun y => isClosed_le continuous_const (continuous_const.dist continuous_id)
    have hUF : U = ⋃ j, F j := by
      ext x
      constructor
      · intro hx
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨j, hj⟩ := radius_small hδ
        refine mem_iUnion.mpr ⟨j, mem_iInter.mpr fun y => ?_⟩
        change radius j ≤ dist (y : X) x
        exact hj.le.trans (le_of_not_gt fun hy => y.property (hball hy))
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        by_contra hn
        have h := mem_iInter.mp hj (⟨x, hn⟩ : ↥(Uᶜ : Set X))
        change radius j ≤ dist x x at h
        rw [dist_self] at h
        exact (not_le_of_gt (radius_pos j)) h
    have he : {ω | (body d (fun i => c i ω) ∩ U).Nonempty} =
        ⋃ j : ℕ, {ω | body d (fun i => c i ω) ⊆ (F j)ᶜ}ᶜ := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff]
      constructor
      · rintro ⟨x, hx, hxU⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hUF ▸ hxU)
        exact ⟨j, fun h => h hx hj⟩
      · rintro ⟨j, hj⟩
        obtain ⟨x, hx, hxF⟩ := not_subset.mp hj
        exact ⟨x, hx, hUF.symm ▸ mem_iUnion.mpr ⟨j, by simpa using hxF⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => (hup _ (hF j).isOpen_compl).compl
  rw [borel_eq_generateFrom_of_subbasis NonemptyCompacts.isTopologicalBasis.eq_generateFrom]
  apply measurable_generateFrom
  rintro T ⟨u, ⟨hu, _, hU⟩, rfl⟩
  have h₀ := hup (⋃₀ u) (isOpen_sUnion hU)
  have h₁ : MeasurableSet (⋂ U : u, {ω | (body d (fun i => c i ω) ∩ U.val).Nonempty}) := by
    haveI : Finite u := hu.to_subtype
    exact MeasurableSet.iInter fun U => hlo U (hU _ U.property)
  convert h₀.inter h₁ using 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rfl

lemma measurable_first (A : ℕ → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    ∃ c : Ω → ℕ, Measurable c ∧
      ∀ ω, (∃ j, ω ∈ A j) → ω ∈ A (c ω) := by
  classical
  let c : Ω → ℕ := fun ω => if h : ∃ j, ω ∈ A j then Nat.find h else 0
  refine ⟨c, ?_, ?_⟩
  · apply measurable_to_countable'
    intro j
    have hset : c ⁻¹' {j} =
        ((⋃ k, A k)ᶜ ∩ {ω | (0 : ℕ) = j}) ∪ (A j ∩ ⋂ k : Fin j, (A k)ᶜ) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
        mem_iUnion, mem_iInter, mem_setOf_eq]
      by_cases h : ∃ k, ω ∈ A k
      · simp only [c, dif_pos h, h, not_true_eq_false, false_and, false_or]
        rw [Nat.find_eq_iff]
        exact and_congr_right fun _ => ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩
      · simp [c, h, show ω ∉ A j from fun hj => h ⟨j, hj⟩]
    rw [hset]
    have hzero : MeasurableSet {ω : Ω | (0 : ℕ) = j} := by
      by_cases hj : (0 : ℕ) = j <;> simp [hj]
    exact ((MeasurableSet.iUnion hA).compl.inter hzero).union
      ((hA j).inter (MeasurableSet.iInter fun k : Fin j => (hA k).compl))
  · intro ω h
    simpa only [c, dif_pos h] using Nat.find_spec h

end MO468905

namespace MO468905

lemma measure_open_gt {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) (t : ℝ≥0∞) :
    IsOpen {p : ProbabilityMeasure X | t < p.toMeasure U} := by
  have h : LowerSemicontinuous (fun p : ProbabilityMeasure X => p.toMeasure U) :=
    lowerSemicontinuous_iff_le_liminf.mpr fun p =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (tendsto_id : Tendsto id (𝓝 p) (𝓝 p)) hU
  exact h.isOpen_preimage t

noncomputable def budget (b : ℝ≥0∞) (i : ℕ) : ℝ≥0∞ := b * ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)

lemma budget_sum (b : ℝ≥0∞) : (∑' i, budget b i) = b := by
  simp only [budget, pow_succ', ← mul_assoc, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

lemma body_mass {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ → X) (c : ℕ → ℕ)
    (b : ℝ≥0∞) (hb : b ≠ ∞)
    (h : ∀ i, 1 - budget b i < ν (cover d (radius i) (c i))) :
    1 - b.toReal ≤ (ν (body d c)).toReal := by
  have hcomp (i : ℕ) : ν (closedCover d (radius i) (c i))ᶜ ≤ budget b i := by
    have hi := (h i).le.trans (measure_mono (cover_subset d (radius i) (c i)))
    rw [measure_compl (closedCover_closed d (radius i) (c i)).measurableSet
      (measure_ne_top _ _), measure_univ]
    exact (tsub_le_tsub_left hi 1).trans tsub_tsub_le
  have hc : ν (body d c)ᶜ ≤ b := by
    unfold body
    rw [compl_iInter]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hcomp).trans_eq (budget_sum b))
  have he := measure_add_measure_compl (μ := ν) (body_closed d c).measurableSet
  rw [measure_univ] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
  linarith [ENNReal.toReal_mono hb hc]

end MO468905

open MO468905

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_468905.main := by
  classical
  intro Ω X mΩ sΩ tX pX mX bX μ hμp hμc P hP Q E hE hμ ε hε
  letI : UpgradedIsCompletelyMetrizableSpace X := upgradeIsCompletelyMetrizable X
  letI : MetricSpace X := UpgradedIsCompletelyMetrizableSpace.toMetricSpace
  letI : CompleteSpace X := UpgradedIsCompletelyMetrizableSpace.toCompleteSpace
  haveI : Nonempty Ω := by
    by_contra h
    have he : (univ : Set Ω) = ∅ := eq_empty_iff_forall_notMem.mpr fun ω _ => h ⟨ω⟩
    have hm : μ univ = 1 := measure_univ
    rw [he, measure_empty] at hm
    exact zero_ne_one hm
  haveI : Nonempty X := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    by_contra h
    have he : (univ : Set X) = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => h ⟨x⟩
    have hm : P 0 ω univ = 1 := measure_univ
    rw [he, measure_empty] at hm
    exact zero_ne_one hm
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let b : ℝ≥0∞ := ENNReal.ofReal ε
  have hb : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hbp : 0 < b := ENNReal.ofReal_pos.mpr hε
  let A (i j : ℕ) : Set Ω := {ω | ∀ n : ℕ, 1 - budget b i < P n ω (cover d (radius i) j)}
  have hA (i j : ℕ) : MeasurableSet (A i j) := by
    change MeasurableSet {ω | ∀ n : ℕ, 1 - budget b i < P n ω (cover d (radius i) j)}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun n =>
      (Kernel.measurable_coe (P n) (cover_open d (radius i) j).measurableSet)
        measurableSet_Ioi
  have hex (ω : Ω) (hω : ω ∈ E) (i : ℕ) : ∃ j, ω ∈ A i j := by
    have hQ : IsCompact (Q ω) := isCompact_iff_isSeqCompact.mpr hω.2
    let V (j : ℕ) : Set (ProbabilityMeasure X) :=
      {p | 1 - budget b i < p.toMeasure (cover d (radius i) j)}
    have hV (j : ℕ) : IsOpen (V j) := measure_open_gt (cover_open d (radius i) j) _
    have ht : 1 - budget b i < 1 := by
      apply ENNReal.sub_lt_self (by simp) (by simp)
      exact mul_ne_zero hbp.ne' (pow_ne_zero _ (by norm_num))
    have hQV : Q ω ⊆ ⋃ j, V j := by
      intro p _
      have hm := (cover_mono d (radius i)).measure_iUnion (μ := p.toMeasure)
      rw [cover_univ d hd (radius_pos i), measure_univ] at hm
      have hl : 1 - budget b i < ⨆ j, p.toMeasure (cover d (radius i) j) := by
        rw [← hm]
        exact ht
      exact mem_iUnion.mpr (lt_iSup_iff.mp hl)
    have hVm : Monotone V := fun j k hjk p hp =>
      lt_of_lt_of_le hp (measure_mono (cover_mono d _ hjk))
    obtain ⟨j, hj⟩ := hQ.elim_directed_cover V hV hQV hVm.directed_le
    exact ⟨j, fun n => hj (mem_range_self n)⟩
  choose c hc hcs using fun i => measurable_first (A i) (hA i)
  refine ⟨fun ω => compactBody d (fun i => c i ω), measurable_compactBody d c hc, ?_⟩
  have hAE : ∀ᵐ ω ∂μ, ω ∈ E := by
    rw [ae_iff]
    change μ Eᶜ = 0
    rw [measure_compl hE (measure_ne_top _ _), hμ, measure_univ, tsub_self]
  filter_upwards [hAE] with ω hω
  intro n
  have hmass := body_mass (P n ω) d (fun i => c i ω) b hb
    (fun i => hcs i ω (hex ω hω i) n)
  rw [ENNReal.toReal_ofReal hε.le] at hmass
  exact hmass
