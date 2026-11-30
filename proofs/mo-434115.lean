import OMAStatements.S_mo_434115
import Mathlib

/-!
The counterexample to the measurability assertion is the real AL space ℓ¹(ω₁).
Ulam's matrix argument gives the Mazur property. The coordinate functionals
span a weak-star dense subspace, but their σ-algebra only sees countably many
coordinates at a time and cannot make the sum of all coordinates measurable.
-/

namespace OMA.P_mo_434115

open MeasureTheory
open scoped Function Topology BigOperators

universe u

/-- an index type of cardinality aleph_1 in universe u -/
abbrev Γ : Type u := (Cardinal.aleph.{u} 1).ord.ToType

instance instMΓ : MeasurableSpace Γ := ⊤

/-- the AL space l1(Γ) -/
abbrev E : Type u := Lp ℝ 1 (Measure.count : Measure Γ)

instance instPosSMulMonoE : PosSMulMono ℝ E :=
  ⟨fun c hc a b hab => by
    rw [← Lp.coeFn_le] at hab ⊢
    filter_upwards [hab, Lp.coeFn_smul c a, Lp.coeFn_smul c b] with x h1 h2 h3
    rw [h2, h3]
    exact smul_le_smul_of_nonneg_left h1 hc⟩

/-- the norm of L1 is additive on the positive cone -/
lemma E_AL : ∀ x y : E, 0 ≤ x → 0 ≤ y → ‖x + y‖ = ‖x‖ + ‖y‖ := by
  intro x y hx hy
  rw [← Lp.coeFn_nonneg] at hx hy
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    ← integral_add (L1.integrable_coeFn x).norm (L1.integrable_coeFn y).norm]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy, Lp.coeFn_add x y] with a h1 h2 h3
  rw [h3]
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, Real.norm_of_nonneg (add_nonneg h1 h2)]

private lemma allMeasurable (s : Set Γ) : MeasurableSet s := by
  trivial

private lemma countable_Iio (a : Γ) : (Set.Iio a).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  exact Cardinal.mk_Iio_toType_ord_lt a

private lemma ulam_positive (μ : Measure Γ) [IsFiniteMeasure μ]
    (h : ∀ a : Γ, μ {a} = 0) : μ = 0 := by
  classical
  have hinj (a : Γ) : ∃ e : Set.Iio a → ℕ, Function.Injective e := by
    haveI : Countable (Set.Iio a) := countable_Iio a
    exact Countable.exists_injective_nat _
  choose e he using hinj
  let A (n : ℕ) (b : Γ) : Set Γ := {a | ∃ hab : b < a, e a ⟨b, hab⟩ = n}
  have hd (n : ℕ) : Pairwise (Disjoint on A n) := by
    intro b c hbc
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨hba, hb⟩ ⟨hca, hc⟩
    exact hbc (congrArg Subtype.val (he a (hb.trans hc.symm)))
  have hcount (n : ℕ) : Set.Countable {b | 0 < μ (A n b)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => allMeasurable _) (hd n)
  have hn : ¬ (Set.univ : Set Γ).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, Cardinal.mk_toType,
      Cardinal.card_ord]
    exact lt_irrefl _
  obtain ⟨b, hb⟩ : ∃ b : Γ, b ∉ ⋃ n, {b | 0 < μ (A n b)} := by
    by_contra! hn'
    exact hn ((Set.countable_iUnion hcount).mono (fun x _ => hn' x))
  have hA (n : ℕ) : μ (A n b) = 0 :=
    le_zero_iff.mp (le_of_not_gt fun hp => hb (Set.mem_iUnion.mpr ⟨n, hp⟩))
  have hu : (⋃ n, A n b) = Set.Ioi b := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_Ioi, A, Set.mem_setOf_eq]
    exact ⟨fun ⟨_, hab, _⟩ => hab, fun hab => ⟨_, hab, rfl⟩⟩
  have htail : μ (Set.Ioi b) = 0 := by
    rw [← hu]
    exact measure_iUnion_null hA
  have hhead : μ (Set.Iic b) = 0 := by
    have hc : (Set.Iic b).Countable := by
      rw [← Set.Iio_union_right]
      exact (countable_Iio b).union (Set.countable_singleton b)
    haveI : NullSingletonClass μ := ⟨h⟩
    exact hc.measure_zero μ
  have hz : μ Set.univ = 0 := by
    rw [← Set.Iic_union_Ioi (a := b)]
    exact measure_union_null hhead htail
  exact Measure.measure_univ_eq_zero.mp hz

/-- Ulam's matrix argument for signed measures on a set of cardinality `ℵ₁`. -/
lemma ulam_aleph_one (s : SignedMeasure Γ) (hs : ∀ γ : Γ, s {γ} = 0) : s = 0 := by
  rw [← VectorMeasure.variation_eq_zero]
  rw [← SignedMeasure.totalVariation_eq_variation]
  apply ulam_positive
  intro a
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_eq_zero
    (allMeasurable _)]
  intro t ht _
  rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl
  · exact s.empty
  · exact hs a

lemma coord_bound (x : E) (γ : Γ) : ‖(x : Γ → ℝ) γ‖ ≤ ‖x‖ := by
  rw [L1.norm_eq_integral_norm]
  have h1 : ∫ a in ({γ} : Set Γ), ‖(x : Γ → ℝ) a‖ ∂(Measure.count : Measure Γ) =
      ‖(x : Γ → ℝ) γ‖ := by
    rw [integral_singleton]; simp
  rw [← h1]
  exact setIntegral_le_integral (L1.integrable_coeFn x).norm
    (Filter.Eventually.of_forall fun a => norm_nonneg _)

/-- the coordinate functional x ↦ x(γ) -/
noncomputable def coord (γ : Γ) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => (x : Γ → ℝ) γ
      map_add' := fun x y => by
        have := Measure.ae_count_iff.mp (Lp.coeFn_add x y) γ
        simpa using this
      map_smul' := fun c x => by
        have := Measure.ae_count_iff.mp (Lp.coeFn_smul c x) γ
        simpa using this }
    1 (fun x => by simpa using coord_bound x γ)

lemma coord_apply (γ : Γ) (x : E) : coord γ x = (x : Γ → ℝ) γ := rfl

private lemma allMeasurableFun (f : Γ → ℝ) : Measurable f :=
  fun _ _ => allMeasurable _

private lemma restrict_memLp (A : Set Γ) (x : E) :
    MemLp (A.indicator (x : Γ → ℝ)) 1 (Measure.count : Measure Γ) :=
  (Lp.memLp x).mono (allMeasurableFun _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => norm_indicator_le_norm_self (x : Γ → ℝ) a)

private noncomputable def restrictVec (A : Set Γ) (x : E) : E :=
  (restrict_memLp A x).toLp _

private lemma restrictVec_apply (A : Set Γ) (x : E) (a : Γ) :
    (restrictVec A x : Γ → ℝ) a = A.indicator (x : Γ → ℝ) a :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp (restrict_memLp A x)) a

private lemma E_ext {x y : E} (h : ∀ a : Γ, (x : Γ → ℝ) a = (y : Γ → ℝ) a) : x = y :=
  Lp.ext (Filter.Eventually.of_forall h)

private noncomputable def projection (A : Set Γ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := restrictVec A
      map_add' := fun x y => by
        apply E_ext
        intro a
        rw [restrictVec_apply, Measure.ae_count_iff.mp (Lp.coeFn_add _ _) a]
        by_cases h : a ∈ A
        · simpa only [Set.indicator_of_mem h, restrictVec_apply, Pi.add_apply] using
            Measure.ae_count_iff.mp (Lp.coeFn_add x y) a
        · simp [Set.indicator_of_notMem h, restrictVec_apply]
      map_smul' := fun c x => by
        apply E_ext
        intro a
        rw [restrictVec_apply, Measure.ae_count_iff.mp (Lp.coeFn_smul _ _) a]
        by_cases h : a ∈ A
        · simpa only [Set.indicator_of_mem h, restrictVec_apply, Pi.smul_apply, RingHom.id_apply] using
            Measure.ae_count_iff.mp (Lp.coeFn_smul c x) a
        · simp [Set.indicator_of_notMem h, restrictVec_apply] }
    1 (fun x => by
      rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      apply integral_mono (L1.integrable_coeFn _).norm (L1.integrable_coeFn x).norm
      intro a
      change ‖(restrictVec A x : Γ → ℝ) a‖ ≤ ‖(x : Γ → ℝ) a‖
      rw [restrictVec_apply]
      exact norm_indicator_le_norm_self (x : Γ → ℝ) a)

private lemma projection_apply (A : Set Γ) (x : E) (a : Γ) :
    (projection A x : Γ → ℝ) a = A.indicator (x : Γ → ℝ) a :=
  restrictVec_apply A x a

private lemma projection_hasSum (A : ℕ → Set Γ) (hd : Pairwise (Disjoint on A)) (x : E) :
    HasSum (fun n => projection (A n) x) (projection (⋃ n, A n) x) := by
  classical
  have hn (n : ℕ) : ‖projection (A n) x‖ = ∫ a in A n, ‖(x : Γ → ℝ) a‖
      ∂(Measure.count : Measure Γ) := by
    rw [L1.norm_eq_integral_norm, ← integral_indicator (allMeasurable _)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro a
    change ‖(projection (A n) x : Γ → ℝ) a‖ = _
    rw [projection_apply]
    by_cases h : a ∈ A n <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have hs : Summable (fun n => ‖projection (A n) x‖) := by
    simp_rw [hn]
    exact (hasSum_integral_iUnion (fun n => allMeasurable (A n)) hd
      (L1.integrable_coeFn x).norm.integrableOn).summable
  convert hs.of_norm.hasSum using 1
  apply E_ext
  intro a
  change coord a (projection (⋃ n, A n) x) = coord a (∑' n, projection (A n) x)
  rw [← hs.of_norm.hasSum.mapL (coord a) |>.tsum_eq]
  simp only [coord_apply, projection_apply]
  by_cases h : a ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    rw [Set.indicator_of_mem h, tsum_eq_single n, Set.indicator_of_mem hn]
    intro m hm
    exact Set.indicator_of_notMem (fun ham => Set.disjoint_left.mp (hd hm) ham hn) _
  · rw [Set.indicator_of_notMem h]
    have hz (n : ℕ) : (A n).indicator (x : Γ → ℝ) a = 0 :=
      Set.indicator_of_notMem (fun han => h (Set.mem_iUnion.mpr ⟨n, han⟩)) _
    simp [hz]

private noncomputable def cutDual (A : Set Γ) (φ : WeakDual ℝ E) : WeakDual ℝ E :=
  φ.toStrongDual.comp (projection A)

private noncomputable def inducedMeasure (L : WeakDual ℝ E →ₗ[ℝ] ℝ) (hL : SeqContinuous L)
    (φ : WeakDual ℝ E) : SignedMeasure Γ where
  measureOf' A := L (cutDual A φ)
  empty' := by
    have hp : projection ∅ = 0 := by
      ext x : 1
      apply E_ext
      intro a
      rw [projection_apply]
      simpa only [ContinuousLinearMap.zero_apply, Set.indicator_empty, Pi.zero_apply] using
        (Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 1 _) a).symm
    change L (φ.toStrongDual.comp (projection ∅)) = 0
    rw [hp, ContinuousLinearMap.comp_zero]
    exact L.map_zero
  not_measurable' := fun A h => (h (allMeasurable A)).elim
  m_iUnion' := by
    intro A _ hd
    have ht : Filter.Tendsto (fun F : Finset ℕ => ∑ n ∈ F, cutDual (A n) φ)
        Filter.atTop (𝓝 (cutDual (⋃ n, A n) φ)) := by
      apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
      intro x
      let ev : WeakDual ℝ E →ₗ[ℝ] ℝ := (topDualPairing ℝ E).flip x
      change Filter.Tendsto (fun F : Finset ℕ => ev (∑ n ∈ F, cutDual (A n) φ))
        Filter.atTop (𝓝 (ev (cutDual (⋃ n, A n) φ)))
      simp only [map_sum]
      exact (projection_hasSum A hd x).mapL φ.toStrongDual
    have hc : Filter.Tendsto (L ∘ (fun F : Finset ℕ => ∑ n ∈ F, cutDual (A n) φ))
        Filter.atTop (𝓝 (L (cutDual (⋃ n, A n) φ))) :=
      Filter.tendsto_iff_seq_tendsto.mpr (fun seq hseq => hL (ht.comp hseq))
    change Filter.Tendsto (fun F : Finset ℕ => ∑ n ∈ F, L (cutDual (A n) φ))
      Filter.atTop (𝓝 (L (cutDual (⋃ n, A n) φ)))
    simpa only [Function.comp_def, map_sum] using hc

private noncomputable def basisVec (a : Γ) : E :=
  indicatorConstLp 1 (measurableSet_singleton a) (by simp) 1

private lemma basisVec_apply (a b : Γ) :
    (basisVec a : Γ → ℝ) b = ({a} : Set Γ).indicator (fun _ => 1) b :=
  Measure.ae_count_iff.mp indicatorConstLp_coeFn b

private lemma cutDual_singleton (a : Γ) (φ : WeakDual ℝ E) :
    cutDual {a} φ = φ (basisVec a) • (coord a : WeakDual ℝ E) := by
  have hp (x : E) : projection {a} x = coord a x • basisVec a := by
    apply E_ext
    intro b
    rw [projection_apply, Measure.ae_count_iff.mp (Lp.coeFn_smul _ _) b]
    simp only [Pi.smul_apply, basisVec_apply, coord_apply]
    by_cases h : b = a
    · subst b
      simp
    · simp [Set.indicator_of_notMem, h]
  apply ContinuousLinearMap.ext
  intro x
  change φ (projection {a} x) = φ (basisVec a) * coord a x
  rw [hp, map_smul, smul_eq_mul, mul_comm]

private lemma cutDual_univ (φ : WeakDual ℝ E) : cutDual Set.univ φ = φ := by
  apply ContinuousLinearMap.ext
  intro x
  change φ (projection Set.univ x) = φ x
  congr 1
  apply E_ext
  intro a
  simp [projection_apply]

private lemma signed_atoms_summable (s : SignedMeasure Γ) :
    Summable (fun a : Γ => ‖s {a}‖) := by
  have hs : (∑' a : Γ, s.totalVariation {a}) ≤ s.totalVariation Set.univ := by
    apply tsum_measure_le_measure_univ (fun a => (measurableSet_singleton a).nullMeasurableSet)
    intro a b hab
    exact (Set.disjoint_singleton.mpr hab).aedisjoint
  have ht := ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top _ _) hs)
  exact ht.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => s.norm_le_totalVariation {a})

/-- The Mazur property follows by removing the singleton masses from the measures induced by
a sequentially weak-star continuous linear functional. -/
lemma E_mazur : ∀ L : WeakDual ℝ E →ₗ[ℝ] ℝ, SeqContinuous L → Continuous L := by
  intro L hL
  let sumCoords : WeakDual ℝ E := (L1.integralCLM : E →L[ℝ] ℝ)
  have hsum (a : Γ) : sumCoords (basisVec a) = 1 := by
    change (L1.integralCLM : E →L[ℝ] ℝ) (basisVec a) = 1
    rw [← L1.integral_eq, L1.integral_eq_integral, basisVec, integral_indicatorConstLp]
    simp
  let s := inducedMeasure L hL sumCoords
  have hat (a : Γ) : s {a} = L (coord a) := by
    change L (cutDual {a} sumCoords) = _
    rw [cutDual_singleton, hsum, one_smul]
  have hs := signed_atoms_summable s
  simp only [hat] at hs
  let v (a : Γ) : E :=
    indicatorConstLp 1 (measurableSet_singleton a) (by simp) (L (coord a))
  have hv (a : Γ) : ‖v a‖ = ‖L (coord a)‖ := by
    dsimp [v]
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    simp
  have hvs : Summable v := by
    apply Summable.of_norm
    simpa only [hv] using hs
  let x : E := ∑' a, v a
  have hx (b : Γ) : coord b x = L (coord b) := by
    change coord b (∑' a, v a) = _
    rw [← (hvs.hasSum.mapL (coord b)).tsum_eq, tsum_eq_single b]
    · exact (Measure.ae_count_iff.mp (indicatorConstLp_coeFn (p := 1)) b).trans
        (Set.indicator_of_mem (Set.mem_singleton b) _)
    · intro a ha
      exact (Measure.ae_count_iff.mp (indicatorConstLp_coeFn (p := 1)) b).trans
        (Set.indicator_of_notMem (by simpa using Ne.symm ha) _)
  let evalX : WeakDual ℝ E →ₗ[ℝ] ℝ := (topDualPairing ℝ E).flip x
  have heval : Continuous evalX := WeakDual.eval_continuous x
  let R : WeakDual ℝ E →ₗ[ℝ] ℝ := L - evalX
  have hR : SeqContinuous R := by
    intro seq p ht
    exact (hL ht).sub (heval.seqContinuous ht)
  have hz (φ : WeakDual ℝ E) : inducedMeasure R hR φ = 0 := by
    apply ulam_aleph_one
    intro a
    change R (cutDual {a} φ) = 0
    have hra : R (coord a) = 0 := sub_eq_zero.mpr (hx a).symm
    calc
      R (cutDual {a} φ) = R (φ (basisVec a) • (coord a : WeakDual ℝ E)) :=
        congrArg R (cutDual_singleton a φ)
      _ = φ (basisVec a) • R (coord a) :=
        R.map_smul (φ (basisVec a)) (coord a : WeakDual ℝ E)
      _ = 0 := by rw [hra, smul_zero]
  have hzero (φ : WeakDual ℝ E) : R φ = 0 := by
    have h := congrArg (fun t : SignedMeasure Γ => t Set.univ) (hz φ)
    change R (cutDual Set.univ φ) = 0 at h
    simpa only [cutDual_univ] using h
  have hEq : L = evalX := by
    ext φ
    exact sub_eq_zero.mp (hzero φ)
  rw [hEq]
  exact heval

/-- V: the span of the coordinate functionals (finitely supported elements of l-infinity) -/
noncomputable def V : Submodule ℝ (WeakDual ℝ E) :=
  Submodule.span ℝ (Set.range fun γ : Γ => (coord γ : WeakDual ℝ E))

/-- ψ: the sum of all coordinates -/
noncomputable def ψ : WeakDual ℝ E := (L1.integralCLM : E →L[ℝ] ℝ)

/-- The coordinate functionals separate points, so their span is weak-star dense. -/
lemma V_dense : Dense (V : Set (WeakDual ℝ E)) := by
  rw [dense_iff_closure_eq]
  by_contra hne
  obtain ⟨χ, hχ⟩ : ∃ χ, χ ∉ closure (V : Set (WeakDual ℝ E)) := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  have hconv : Convex ℝ (closure (V : Set (WeakDual ℝ E))) := (Submodule.convex V).closure
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    (topDualPairing ℝ E).weakBilin_withSeminorms.toLocallyConvexSpace
  obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed hconv isClosed_closure hχ
  have h0 : ∀ v ∈ (V : Set (WeakDual ℝ E)), f v = 0 := by
    intro v hv
    by_contra hfv
    have hmem : ((u - 1) / f v) • v ∈ closure (V : Set (WeakDual ℝ E)) :=
      subset_closure (V.smul_mem _ hv)
    have := hb _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv] at this
    linarith
  have hu : u < 0 := by
    have := hb 0 (subset_closure V.zero_mem)
    simpa using this
  obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) f
  have hfy : ∀ φ : WeakDual ℝ E, f φ = φ y := fun φ => by rw [← hy]; rfl
  have hy0 : y = 0 := by
    have hc : ∀ γ, (y : Γ → ℝ) γ = 0 := fun γ => by
      have := h0 (coord γ) (Submodule.subset_span ⟨γ, rfl⟩)
      have h2 := hfy (coord γ : WeakDual ℝ E)
      exact h2.symm.trans this
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 (Measure.count : Measure Γ)] with a ha
    rw [ha, hc a]
    rfl
  have := hfy χ
  rw [hy0, map_zero] at this
  linarith

/-- sets of E that depend only on the coordinates in C -/
def Dep (C : Set Γ) (A : Set E) : Prop :=
  ∀ x y : E, (∀ γ ∈ C, (x : Γ → ℝ) γ = (y : Γ → ℝ) γ) → (x ∈ A ↔ y ∈ A)

/-- the sigma-algebra of sets depending on countably many coordinates -/
def Mc : MeasurableSpace E where
  MeasurableSet' A := ∃ C : Set Γ, C.Countable ∧ Dep C A
  measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => by simp⟩
  measurableSet_compl A := by
    rintro ⟨C, hC, hd⟩
    exact ⟨C, hC, fun x y h => by simp only [Set.mem_compl_iff]; rw [hd x y h]⟩
  measurableSet_iUnion A := by
    intro h
    choose C hC hd using h
    refine ⟨⋃ i, C i, Set.countable_iUnion hC, fun x y hxy => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => hd i x y (fun γ hγ => hxy γ (Set.mem_iUnion.mpr ⟨i, hγ⟩))

lemma V_dep (φ : WeakDual ℝ E) (hφ : φ ∈ V) : ∃ C : Set Γ, C.Countable ∧
    ∀ x y : E, (∀ γ ∈ C, (x : Γ → ℝ) γ = (y : Γ → ℝ) γ) → φ x = φ y := by
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨γ, rfl⟩ := h
    exact ⟨{γ}, Set.countable_singleton γ, fun x y h => h γ rfl⟩
  | zero => exact ⟨∅, Set.countable_empty, fun x y _ => rfl⟩
  | add φ₁ φ₂ _ _ h1 h2 =>
    obtain ⟨C1, hC1, e1⟩ := h1
    obtain ⟨C2, hC2, e2⟩ := h2
    refine ⟨C1 ∪ C2, hC1.union hC2, fun x y h => ?_⟩
    have a1 := e1 x y (fun γ hγ => h γ (Or.inl hγ))
    have a2 := e2 x y (fun γ hγ => h γ (Or.inr hγ))
    change φ₁ x + φ₂ x = φ₁ y + φ₂ y
    rw [a1, a2]
  | smul c φ _ h =>
    obtain ⟨C, hC, e⟩ := h
    refine ⟨C, hC, fun x y hxy => ?_⟩
    change c * φ x = c * φ y
    rw [e x y hxy]

lemma Γ_uncountable : ¬ Countable Γ := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Cardinal.card_ord, not_le]
  exact Cardinal.aleph0_lt_aleph_one

/-- ψ is not measurable for the sigma-algebra generated by V: sets in it depend on countably
many coordinates, and Γ is uncountable. -/
lemma ψ_not_meas : ¬ @Measurable E ℝ
    (⨆ φ : V, MeasurableSpace.comap (fun x : E => (φ : WeakDual ℝ E) x) (borel ℝ))
    (borel ℝ) (fun x : E => ψ x) := by
  intro hm
  have hle : (⨆ φ : V, MeasurableSpace.comap (fun x : E => (φ : WeakDual ℝ E) x) (borel ℝ)) ≤
      Mc := by
    refine iSup_le fun φ => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro B _
    obtain ⟨C, hC, e⟩ := V_dep φ φ.2
    exact ⟨C, hC, fun x y h => by simp only [Set.mem_preimage]; rw [e x y h]⟩
  have hm' : @Measurable E ℝ Mc (borel ℝ) (fun x : E => ψ x) := hm.mono hle le_rfl
  have hB : MeasurableSet[borel ℝ] (Set.Ioi (1 / 2 : ℝ)) := by
    borelize ℝ
    exact measurableSet_Ioi
  obtain ⟨C, hC, hd⟩ := hm' hB
  obtain ⟨γ, hγ⟩ : ∃ γ, γ ∉ C := by
    by_contra h
    push Not at h
    apply Γ_uncountable
    rw [← Set.countable_univ_iff]
    exact hC.mono (fun g _ => h g)
  have hfin : (Measure.count : Measure Γ) {γ} ≠ ⊤ := by simp
  let y : E := indicatorConstLp 1 (measurableSet_singleton γ) hfin (1 : ℝ)
  have hy : ∀ a, (y : Γ → ℝ) a = ({γ} : Set Γ).indicator (fun _ => (1 : ℝ)) a :=
    Measure.ae_count_iff.mp indicatorConstLp_coeFn
  have h0 : ∀ a, ((0 : E) : Γ → ℝ) a = 0 :=
    Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 1 (Measure.count : Measure Γ))
  have hagree : ∀ δ ∈ C, ((0 : E) : Γ → ℝ) δ = (y : Γ → ℝ) δ := by
    intro δ hδ
    have hne : δ ≠ γ := fun h => hγ (h ▸ hδ)
    rw [h0, hy, Set.indicator_of_notMem (by simpa using hne)]
  have key := hd 0 y hagree
  have hψy : ψ y = 1 := by
    change (L1.integralCLM : E →L[ℝ] ℝ) y = 1
    rw [← L1.integral_eq, L1.integral_eq_integral, integral_indicatorConstLp]
    simp
  have hψ0 : ψ (0 : E) = 0 := map_zero _
  simp only [Set.mem_preimage, Set.mem_Ioi] at key
  rw [hψy, hψ0] at key
  norm_num at key

lemma E_bad : ∃ V : Submodule ℝ (WeakDual ℝ E), Dense (V : Set (WeakDual ℝ E)) ∧
    ∃ ψ : WeakDual ℝ E, ¬ @Measurable E ℝ
      (⨆ φ : V, MeasurableSpace.comap (fun x : E => (φ : WeakDual ℝ E) x) (borel ℝ))
      (borel ℝ) (fun x : E => ψ x) :=
  ⟨V, V_dense, ψ, ψ_not_meas⟩

theorem main_thm : type_of% @OMA.S_mo_434115.main.{u} := by
  intro h
  obtain ⟨V, hV, ψ, hψ⟩ := E_bad.{u}
  exact hψ (h E E_AL E_mazur V hV ψ)

end OMA.P_mo_434115

theorem OMA.solution : type_of% @OMA.S_mo_434115.main := by
  exact OMA.P_mo_434115.main_thm
