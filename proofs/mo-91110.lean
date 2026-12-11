import OMAStatements.S_mo_91110
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UrysohnsLemma

open Set Filter Topology
open scoped ComplexConjugate

namespace OMA.Mo91110

private structure Index where
  val : ℝ

private instance : TopologicalSpace Index := ⊥
private instance : DiscreteTopology Index := ⟨rfl⟩

private abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev Interior := Metric.ball (0 : ℂ) 1
private abbrev Carrier := Disk ⊕ OnePoint Index

private instance : CompactSpace Disk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private noncomputable def onDisk (f : C(Carrier, ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ Disk then f (Sum.inl ⟨z, h⟩) else 0

private theorem onDisk_apply (f : C(Carrier, ℂ)) {z : ℂ} (h : z ∈ Interior) :
    onDisk f z = f (Sum.inl ⟨z, Metric.ball_subset_closedBall h⟩) := by
  simp [onDisk, Metric.ball_subset_closedBall h]

private noncomputable def algebra : Subalgebra ℂ C(Carrier, ℂ) where
  carrier := {f | DifferentiableOn ℂ (onDisk f) Interior}
  mul_mem' {f g} hf hg := by
    refine (hf.mul hg).congr (fun z hz => ?_)
    change onDisk (f * g) z = onDisk f z * onDisk g z
    simp only [onDisk_apply _ hz]
    rfl
  add_mem' {f g} hf hg := by
    refine (hf.add hg).congr (fun z hz => ?_)
    change onDisk (f + g) z = onDisk f z + onDisk g z
    simp only [onDisk_apply _ hz]
    rfl
  algebraMap_mem' c := by
    exact (differentiableOn_const (c := c)).congr
      (fun z hz => by rw [onDisk_apply _ hz]; rfl)

set_option maxHeartbeats 600000 in
private theorem closed_algebra : IsClosed (algebra : Set C(Carrier, ℂ)) := by
  apply isClosed_of_closure_subset
  intro f hf
  let l := 𝓝[(algebra : Set C(Carrier, ℂ))] f
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
  have ht : Tendsto id l (𝓝 f) := nhdsWithin_le_nhds
  have hu : TendstoUniformlyOn onDisk (onDisk f) l Interior := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with g hg z hz
    rw [onDisk_apply _ hz, onDisk_apply _ hz]
    have hgf : dist g f < ε := hg
    exact (ContinuousMap.dist_apply_le_dist (f := f) (g := g)
      (Sum.inl ⟨z, Metric.ball_subset_closedBall hz⟩)).trans_lt (dist_comm g f ▸ hgf)
  exact hu.tendstoLocallyUniformlyOn.differentiableOn self_mem_nhdsWithin Metric.isOpen_ball

private def sumMap (f : Disk → ℂ) (g : OnePoint Index → ℂ)
    (hf : Continuous f) (hg : Continuous g) : C(Carrier, ℂ) :=
  ⟨Sum.elim f g, continuous_sum_dom.mpr ⟨hf, hg⟩⟩

private theorem mem_of_const (c : ℂ) (g : OnePoint Index → ℂ) (hg : Continuous g) :
    sumMap (fun _ => c) g continuous_const hg ∈ algebra := by
  exact (differentiableOn_const (c := c)).congr
    (fun z hz => by rw [onDisk_apply _ hz]; rfl)

private theorem separates : algebra.SeparatesPoints := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      let f := sumMap Subtype.val (fun _ => 0) continuous_subtype_val continuous_const
      have hf : f ∈ algebra := differentiable_id.differentiableOn.congr
        (fun z hz => by rw [onDisk_apply _ hz]; rfl)
      refine ⟨f, ⟨f, hf, rfl⟩, ?_⟩
      exact fun he => hxy (congrArg Sum.inl (Subtype.ext he))
    | inr y =>
      let f := sumMap (fun _ => 0) (fun _ => 1) continuous_const continuous_const
      exact ⟨f, ⟨f, mem_of_const 0 _ _, rfl⟩, zero_ne_one⟩
  | inr x =>
    cases y with
    | inl y =>
      let f := sumMap (fun _ => 0) (fun _ => 1) continuous_const continuous_const
      exact ⟨f, ⟨f, mem_of_const 0 _ _, rfl⟩, one_ne_zero⟩
    | inr y =>
      have h : x ≠ y := fun he => hxy (congrArg Sum.inr he)
      obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
        (Set.disjoint_singleton.mpr h)
      let f := sumMap (fun _ => 0) (fun z => (g z : ℂ)) continuous_const
        (Complex.continuous_ofReal.comp g.continuous)
      refine ⟨f, ⟨f, mem_of_const 0 _ _, rfl⟩, fun he => ?_⟩
      have h0 := hg0 (show x ∈ ({x} : Set (OnePoint Index)) from rfl)
      have h1 := hg1 (show y ∈ ({y} : Set (OnePoint Index)) from rfl)
      change (g x : ℂ) = (g y : ℂ) at he
      exact zero_ne_one (h0 ▸ h1 ▸ Complex.ofReal_injective he)

private theorem proper : algebra ≠ ⊤ := by
  intro h
  let f := sumMap (fun z => conj (z : ℂ)) (fun _ => 0)
    (Complex.continuous_conj.comp continuous_subtype_val) continuous_const
  have hf : f ∈ algebra := by rw [h]; trivial
  have ha : DifferentiableOn ℂ (conj : ℂ → ℂ) Interior :=
    (show DifferentiableOn ℂ (onDisk f) Interior from hf).congr
      (fun z hz => by rw [onDisk_apply _ hz]; rfl)
  have hz : (0 : ℂ) ∈ Interior := Metric.mem_ball_self zero_lt_one
  have hd := (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt
  have he := hd.restrictScalars ℝ |>.unique
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := (0 : ℂ)))
  let d := fderiv ℂ (conj : ℂ → ℂ) 0
  have happ (z : ℂ) : d z = conj z :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L z) he
  have hI : d Complex.I = Complex.I := by
    simpa [happ 1] using d.map_smul Complex.I (1 : ℂ)
  have hbad : Complex.I = -Complex.I := hI.symm.trans (by simpa using happ Complex.I)
  have hi := congrArg Complex.im hbad
  norm_num at hi

private noncomputable def evaluation (A : Subalgebra ℂ C(Carrier, ℂ)) (x : Carrier) :
    WeakDual.characterSpace ℂ A := by
  let L : A →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ x).comp A.toSubmodule.subtypeL
  let φ : WeakDual ℂ A := L
  refine ⟨φ, ?_, fun _ _ => rfl⟩
  intro he
  have h1 := congrArg (fun v : WeakDual ℂ A => v (1 : A)) he
  exact zero_ne_one h1.symm

private theorem continuous_evaluation (A : Subalgebra ℂ C(Carrier, ℂ)) :
    Continuous (evaluation A) := by
  apply continuous_induced_rng.mpr
  apply WeakBilin.continuous_of_continuous_eval
  intro f
  exact (f : C(Carrier, ℂ)).continuous

private theorem injective_evaluation (A : Subalgebra ℂ C(Carrier, ℂ))
    (hA : A.SeparatesPoints) : Function.Injective (evaluation A) := by
  intro x y h
  by_contra hn
  obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := hA hn
  exact hne (congrArg (fun φ : WeakDual.characterSpace ℂ A => φ ⟨f, hf⟩) h)

private theorem not_metrizable :
    ¬ TopologicalSpace.MetrizableSpace (WeakDual.characterSpace ℂ algebra) := by
  intro h
  have := h
  have he := (continuous_evaluation algebra).isClosedEmbedding
    (injective_evaluation algebra separates)
  have : TopologicalSpace.MetrizableSpace Carrier := he.isEmbedding.metrizableSpace
  letI : MetricSpace Carrier := TopologicalSpace.metrizableSpaceMetric Carrier
  have : SecondCountableTopology Index :=
    ((Topology.IsEmbedding.inr (X := Disk)).comp
      OnePoint.isOpenEmbedding_coe.isEmbedding).secondCountableTopology
  have : Countable Index := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact (not_countable : ¬ Countable ℝ)
    (Function.Injective.countable (f := Index.mk) (fun _ _ hxy => congrArg Index.val hxy))

end OMA.Mo91110

theorem OMA.solution : type_of% @OMA.S_mo_91110.main :=
  ⟨OMA.Mo91110.Carrier, inferInstance, inferInstance, inferInstance,
    OMA.Mo91110.algebra, OMA.Mo91110.closed_algebra, OMA.Mo91110.separates,
    OMA.Mo91110.proper, OMA.Mo91110.not_metrizable⟩
