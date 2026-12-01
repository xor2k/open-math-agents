import OMAStatements.S_mo_268727
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set TopologicalSpace
open scoped Distributions

namespace OMA.P_mo_268727

open OMA.S_mo_268727

private abbrev origin : Compacts ℝ := {0}

private abbrev tests (U : Neighborhood origin) :=
  𝓓((OrderDual.ofDual U).1, ℝ)

private noncomputable abbrev includeTests (V U : Neighborhood origin) :
    tests V →L[ℝ] tests U :=
  TestFunction.monoCLM ℝ

private theorem includeTests_coe {U V : Neighborhood origin} (h : U ≤ V) (f : tests V) :
    (includeTests V U f : ℝ → ℝ) = f := by
  have hUV : (OrderDual.ofDual V).1 ≤ (OrderDual.ofDual U).1 := h
  simp only [includeTests, TestFunction.monoCLM_apply, le_refl, true_and, hUV, if_true]

private theorem transition_apply {U V : Neighborhood origin} (h : U ≤ V)
    (T : onOpen U) (f : tests V) :
    transition U V h T f = T (includeTests V U f) := rfl

private noncomputable abbrev restrictLinear (U V : Neighborhood origin) (h : U ≤ V) :
    onOpen U →ₗ[ℝ] onOpen V :=
  (transition U V h).toLinearMap

private instance : DirectedSystem (fun U : Neighborhood origin => onOpen U)
    (restrictLinear · · ·) where
  map_self U T := by
    change transition U U le_rfl T = T
    ext f
    rw [transition_apply]
    exact congrArg T (DFunLike.coe_injective (includeTests_coe le_rfl f))
  map_map S V U hUV hVS T := by
    change transition V S hVS (transition U V hUV T) = transition U S (hUV.trans hVS) T
    ext f
    rw [transition_apply, transition_apply, transition_apply]
    congr 1
    apply DFunLike.coe_injective
    rw [includeTests_coe hUV, includeTests_coe hVS, includeTests_coe (hUV.trans hVS)]

private instance : IsDirectedOrder (Neighborhood origin) where
  directed U V := by
    refine ⟨OrderDual.toDual
        ⟨(OrderDual.ofDual U).1 ⊓ (OrderDual.ofDual V).1,
          subset_inter (OrderDual.ofDual U).2 (OrderDual.ofDual V).2⟩,
      ?_, ?_⟩
    · exact (inf_le_left : (OrderDual.ofDual U).1 ⊓ (OrderDual.ofDual V).1 ≤
        (OrderDual.ofDual U).1)
    · exact (inf_le_right : (OrderDual.ofDual U).1 ⊓ (OrderDual.ofDual V).1 ≤
        (OrderDual.ofDual V).1)

private noncomputable def dirac (U : Neighborhood origin) : onOpen U :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp
    (TestFunction.toBoundedContinuousFunctionCLM ℝ)

private theorem dirac_ne_zero (U : Neighborhood origin) : dirac U ≠ 0 := by
  have h₀ : (0 : ℝ) ∈ (OrderDual.ofDual U).1 :=
    (OrderDual.ofDual U).2 (by simp [origin])
  obtain ⟨f, hs, hc, hdiff, _, hval⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) ((OrderDual.ofDual U).1.2.mem_nhds h₀)
  let φ : tests U := ⟨f, hdiff, hc, hs⟩
  intro hz
  have h : f 0 = 0 := DFunLike.congr_fun hz φ
  exact one_ne_zero (hval.symm.trans h)

private theorem transition_dirac {U V : Neighborhood origin} (h : U ≤ V) :
    transition U V h (dirac U) = dirac V := by
  ext f
  rw [transition_apply]
  exact congrFun (includeTests_coe h f) 0

private theorem singleton_test_eq_zero (f : 𝓓_{origin}(ℝ, ℝ)) : f = 0 := by
  have hs : Function.support (f : ℝ → ℝ) ⊆ ({0} : Set ℝ) :=
    (subset_tsupport f).trans f.tsupport_subset
  have hi := f.contDiff.continuous.isOpen_support.subset_interior_iff.mpr hs
  rw [interior_singleton] at hi
  ext x
  by_contra hx
  exact hi (Function.mem_support.mpr hx)

end OMA.P_mo_268727

open OMA.S_mo_268727 OMA.P_mo_268727 in
/-- The Dirac germ at the origin survives in the algebraic direct limit even though every smooth
test function supported in the singleton is zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268727.main) := by
  classical
  intro h
  let W := Module.DirectLimit (fun U : Neighborhood origin => onOpen U) restrictLinear
  let : TopologicalSpace W := ⊤
  let : IsTopologicalAddGroup W :=
    { continuous_add := continuous_top, continuous_neg := continuous_top }
  let : ContinuousSMul ℝ W := ⟨continuous_top⟩
  let : LocallyConvexSpace ℝ W := by
    apply (locallyConvexSpace_iff_exists_convex_subset ℝ W).mpr
    intro x s hs
    rw [nhds_top] at hs
    exact ⟨univ, Filter.univ_mem, convex_univ, (Filter.mem_top.mp hs).ge⟩
  let F (U : Neighborhood origin) : onOpen U →L[ℝ] W :=
    ⟨Module.DirectLimit.of ℝ (Neighborhood origin) _ restrictLinear U, continuous_top⟩
  have compat (U V : Neighborhood origin) (hUV : U ≤ V) (T : onOpen U) :
      F V (transition U V hUV T) = F U T :=
    Module.DirectLimit.of_f (hij := hUV)
  obtain ⟨L, hL, _⟩ := h ℝ origin W F compat
  let U : Neighborhood origin := OrderDual.toDual ⟨⊤, by simp⟩
  have hz : restriction U (dirac U) = 0 := by
    ext f
    rw [singleton_test_eq_zero f, map_zero, map_zero]
  have hg : Module.DirectLimit.of ℝ (Neighborhood origin) _ restrictLinear U (dirac U) = 0 := by
    change F U (dirac U) = 0
    rw [← hL U (dirac U), hz, map_zero]
  obtain ⟨V, hUV, hzV⟩ := Module.DirectLimit.of.zero_exact hg
  change transition U V hUV (dirac U) = 0 at hzV
  exact dirac_ne_zero V ((transition_dirac hUV).symm.trans hzV)
