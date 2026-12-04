import OMAStatements.S_mo_328645
open OMA.S_mo_328645
open scoped InnerProductSpace

lemma OMA.mo328645_continuous_smul (A E : Type) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E]
    [CStarModule A E] (a : A) : Continuous (fun x : E => a • x) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖a‖₊) ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  change ‖a • (x - y)‖ ≤ ‖a‖ * ‖x - y‖
  generalize x - y = z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, CStarModule.norm_sq_eq A (x := a • z), CStarModule.norm_sq_eq A (x := z)]
  have hleft : ⟪a • z, z⟫_A = ⟪z, z⟫_A * star a := by
    rw [← CStarModule.star_inner z (a • z), CStarModule.inner_op_smul_right, star_mul,
      CStarModule.star_inner]
  rw [CStarModule.inner_op_smul_right, hleft]
  calc
    ‖a * (⟪z, z⟫_A * star a)‖ ≤ ‖a‖ * ‖⟪z, z⟫_A * star a‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * (‖⟪z, z⟫_A‖ * ‖star a‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖a‖ ^ 2 * ‖⟪z, z⟫_A‖ := by
      rw [norm_star]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_328645.main := by
  classical
  intro A E _ _ _ _ _ _ _ _ dom T _ hd
  have hc : Continuous (fun p : E × E => ⟪p.1, p.2⟫_A) :=
    CStarModule.continuous_inner
  have hv : ∀ y : E, (0, y) ∈ closure (graph T) → y = 0 := by
    intro y hy
    have hz : adjointDomain T ⊆ {w : E | ⟪y, w⟫_A = 0} := by
      intro w hw
      obtain ⟨z, h⟩ := hw
      have hclosed : IsClosed {p : E × E | ⟪p.2, w⟫_A = ⟪p.1, z⟫_A} :=
        isClosed_eq (hc.comp (continuous_snd.prodMk continuous_const))
          (hc.comp (continuous_fst.prodMk continuous_const))
      have hgraph : graph T ⊆ {p : E × E | ⟪p.2, w⟫_A = ⟪p.1, z⟫_A} := by
        rintro p ⟨x, rfl⟩
        exact h x
      have hh : ⟪y, w⟫_A = ⟪(0 : E), z⟫_A := closure_minimal hgraph hclosed hy
      exact hh.trans CStarModule.inner_zero_left
    have hclosed : IsClosed {w : E | ⟪y, w⟫_A = 0} :=
      isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hmem : y ∈ closure (adjointDomain T) := hd y
    exact CStarModule.inner_self.mp (closure_minimal hz hclosed hmem)
  let _ : ContinuousConstSMul A E := ⟨OMA.mo328645_continuous_smul A E⟩
  let G := (dom.subtype.prod T).range.topologicalClosure
  have hG : (G : Set (E × E)) = closure (graph T) :=
    Submodule.topologicalClosure_coe _
  let F : G →ₗ[A] E := (LinearMap.fst A E E).comp G.subtype
  have hF : Function.Injective F := by
    intro u v huv
    have hu : (u : E × E).1 = (v : E × E).1 := huv
    have hm : (0, (u : E × E).2 - (v : E × E).2) ∈ G := by
      simpa only [Prod.sub_def, hu, sub_self] using G.sub_mem u.property v.property
    change (0, (u : E × E).2 - (v : E × E).2) ∈ (G : Set (E × E)) at hm
    rw [hG] at hm
    exact Subtype.ext (Prod.ext hu (sub_eq_zero.mp (hv _ hm)))
  let e : G ≃ₗ[A] F.range := LinearEquiv.ofInjective F hF
  let S : F.range →ₗ[A] E := ((LinearMap.snd A E E).comp G.subtype).comp e.symm.toLinearMap
  have hfirst (g : G) : (e g : E) = (g : E × E).1 :=
    LinearEquiv.ofInjective_apply F g
  refine ⟨F.range, S, ?_⟩
  rw [← hG]
  apply Set.Subset.antisymm
  · rintro p ⟨x, rfl⟩
    have hp : ((e.symm x : G) : E × E).1 = (x : E) :=
      (hfirst (e.symm x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
    have he : ((e.symm x : G) : E × E) = ((x : E), S x) := Prod.ext hp rfl
    change ((x : E), S x) ∈ (G : Set (E × E))
    rw [← he]
    exact (e.symm x).property
  · intro p hp
    refine ⟨e ⟨p, hp⟩, Prod.ext (hfirst _) ?_⟩
    change ((e.symm (e (⟨p, hp⟩ : G)) : G) : E × E).2 = p.2
    rw [e.symm_apply_apply]
