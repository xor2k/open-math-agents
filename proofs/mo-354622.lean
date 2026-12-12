import OMAStatements.S_mo_354622

open OMA.S_mo_354622
open scoped Manifold ContDiff

namespace OMA.Mo354622Proof

private instance : Unique (E 0) :=
  ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩

private instance : ChartedSpace (E 0) Unit :=
  ChartedSpace.ofDiscreteTopology

private noncomputable def presentation (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : ModelPresentation 0 Unit := by
  letI : ChartedSpace (E 0) G := ChartedSpace.ofDiscreteTopology
  letI : IsManifold 𝓘(ℝ, E 0) ∞ G := IsManifold.of_discreteTopology _
  letI : ContMDiffMul 𝓘(ℝ, E 0) ∞ G := ⟨contMDiff_of_discreteTopology⟩
  letI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  letI : Subsingleton (DoubleQuotient (⊤ : Subgroup G) ⊥) :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b => congrArg Quotient.mk'' (Subsingleton.elim a b)⟩
  letI : Unique (DoubleQuotient (⊤ : Subgroup G) ⊥) :=
    ⟨⟨doubleQuotientMk ⊤ ⊥ 1⟩, fun _ => Subsingleton.elim _ _⟩
  exact
    { G := G
      dim := 0
      smooth := inferInstance
      lie := ⟨contMDiff_of_discreteTopology⟩
      H := ⊤
      Γ := ⊥
      compactH := (Set.toFinite _).isCompact
      discreteGamma := inferInstance
      simplyConnected := by
        rw [simply_connected_iff_unique_homotopic]
        refine ⟨inferInstance, fun x y => ?_⟩
        have hxy : y = x := Subsingleton.elim _ _
        subst y
        refine ⟨⟨⟨Path.Homotopic.Quotient.mk (Path.refl x)⟩, ?_⟩⟩
        intro q
        refine Quotient.inductionOn q fun p => ?_
        apply congrArg Path.Homotopic.Quotient.mk
        ext t
        apply Subsingleton.elim
      freeGamma := fun γ _ _ => Subtype.ext (Subgroup.mem_bot.mp γ.property)
      identify := Homeomorph.homeomorphOfUnique _ _
      smoothProjection := contMDiff_of_discreteTopology }

end OMA.Mo354622Proof

open OMA.Mo354622Proof

theorem OMA.solution : type_of% @OMA.S_mo_354622.main := by
  refine ⟨0, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, IsManifold.of_discreteTopology _,
    presentation Unit, presentation (Multiplicative (ZMod 2)), ?_⟩
  rintro ⟨f, _⟩
  let : ChartedSpace (E 0) (Multiplicative (ZMod 2)) := ChartedSpace.ofDiscreteTopology
  change Diffeomorph 𝓘(ℝ, E 0) 𝓘(ℝ, E 0) Unit (Multiplicative (ZMod 2)) ∞ at f
  have h : (Multiplicative.ofAdd (0 : ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    f.toEquiv.symm.injective (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg Multiplicative.toAdd h)
