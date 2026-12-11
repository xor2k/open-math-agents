import OMAStatements.S_mo_333984
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.ZMod

open scoped Manifold ContDiff
open Set

namespace OMA.Mo333984

private abbrev G := Multiplicative (ZMod 2)
private abbrev N := Circle ⊕ Circle

private def toggle : G := Multiplicative.ofAdd 1

private theorem toggle_ne : toggle ≠ 1 := by decide
private theorem toggle_sq : toggle * toggle = 1 := by decide

private theorem casesG (g : G) : g = 1 ∨ g = toggle := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases a <;> decide

private instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G :=
  ChartedSpace.ofDiscreteTopology

private instance : LieGroup (𝓡 0) ∞ G where
  toIsManifold := IsManifold.of_discreteTopology _
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

private abbrev action {X : Type} (f : X → X) (hf : Function.Involutive f) : MulAction G X where
  smul g x := if g = 1 then x else f x
  one_smul x := if_pos rfl
  mul_smul g h x := by
    change (if g * h = 1 then x else f x) =
      (if g = 1 then (if h = 1 then x else f x) else f (if h = 1 then x else f x))
    rcases casesG g with rfl | rfl <;> rcases casesG h with rfl | rfl <;>
      simp [toggle_ne, toggle_sq, hf x]

private def swap : N → N := Sum.elim Sum.inr Sum.inl

private theorem neg_involutive : Function.Involutive (Neg.neg : Circle → Circle) := by
  intro x
  apply Subtype.ext
  simp

private theorem swap_involutive : Function.Involutive swap := by
  intro x
  cases x <;> rfl

private noncomputable instance : MulAction G Circle := action Neg.neg neg_involutive

private instance : MulAction G N := action swap swap_involutive

private theorem smoothAction {X : Type} {d : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] {f : X → X}
    (hf : Function.Involutive f) (hs : ContMDiff (𝓡 d) (𝓡 d) ∞ f) :
    ContMDiff ((𝓡 0).prod (𝓡 d)) (𝓡 d) ∞
      (fun p : G × X => (action f hf).smul p.1 p.2) := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  refine ⟨{p.1} ×ˢ univ, (isOpen_discrete _).prod isOpen_univ, ⟨rfl, mem_univ _⟩, ?_⟩
  have heq (q : G × X) (hq : q ∈ ({p.1} ×ˢ univ : Set (G × X))) : q.1 = p.1 := hq.1
  by_cases hp : p.1 = 1
  · apply contMDiff_snd.contMDiffOn.congr
    intro q hq
    change (if q.1 = 1 then q.2 else f q.2) = q.2
    simp [heq q hq, hp]
  · apply (hs.comp contMDiff_snd).contMDiffOn.congr
    intro q hq
    change (if q.1 = 1 then q.2 else f q.2) = f q.2
    simp [heq q hq, hp]

private theorem smoothNeg : ContMDiff (𝓡 1) (𝓡 1) ∞ (Neg.neg : Circle → Circle) := by
  apply (contMDiff_mul_left (a := (-1 : Circle))).congr
  intro x
  apply Subtype.ext
  simp

private theorem smoothSwap : ContMDiff (𝓡 1) (𝓡 1) ∞ swap :=
  ContMDiff.inr.sumElim ContMDiff.inl

private theorem freeAction {X : Type} {f : X → X} (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) (g : G) (x : X) (h : (action f hf).smul g x = x) : g = 1 := by
  by_contra hg
  change (if g = 1 then x else f x) = x at h
  exact hne x (by simpa [hg] using h)

private theorem freeCircle (g : G) (x : Circle) (h : g • x = x) : g = 1 :=
  freeAction neg_involutive Circle.neg_ne_self g x h

private theorem freeSum (g : G) (x : N) (h : g • x = x) : g = 1 :=
  freeAction swap_involutive (by intro y; cases y <;> simp [swap]) g x h

private theorem proper {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (h : Continuous f) : IsProperMap f :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h, h.isClosedMap, fun _ => (isClosed_singleton.preimage h).isCompact⟩

private def component : N → G := Sum.elim (fun _ => 1) (fun _ => toggle)

private theorem continuousComponent : Continuous component :=
  continuous_const.sumElim continuous_const

private theorem component_toggle (x : N) : component (toggle • x) ≠ component x := by
  change component (if toggle = 1 then x else swap x) ≠ component x
  cases x <;> simp [toggle_ne, toggle_ne.symm, swap, component]

end OMA.Mo333984

open OMA.Mo333984 in
theorem OMA.solution : type_of% @OMA.S_mo_333984.main := by
  have hM : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : G × Circle => p.1 • p.2) := smoothAction neg_involutive smoothNeg
  have hN : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : G × N => p.1 • p.2) := smoothAction swap_involutive smoothSwap
  refine ⟨G, Circle, N, 0, 1, 1,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    by decide, by decide, hM, hN, freeCircle, freeSum,
    proper (hM.continuous.prodMk continuous_snd), proper (hN.continuous.prodMk continuous_snd),
    univ, univ, fun _ => Sum.inl 1, isOpen_univ, ⟨1, mem_univ _⟩,
    isOpen_univ, ⟨Sum.inl 1, mem_univ _⟩, fun _ _ => mem_univ _,
    contMDiff_const.contMDiffOn, ?_⟩
  intro U V s _ _ hU _ _ _ _ hs he
  have hcont : Continuous s := continuousOn_univ.mp (hs.mono hU)
  have hc : component (s (toggle • (1 : Circle))) = component (s 1) :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace Circle)
      (continuousComponent.comp hcont)
  rw [he toggle 1 (hU (mem_univ _))] at hc
  exact component_toggle (s 1) hc
