import OMAStatements.S_mo_239190

open OMA.S_mo_239190
open OMA.S_mo_239190.GroupoidData

namespace OMA.Mo239190Proof

def unitGroupoid (X : Type*) : GroupoidData X X where
  r := id
  s := id
  unit := id
  mul := fun a _ => a
  inv := id

lemma unitGroupoid_etale (X : Type*) [TopologicalSpace X] :
    (unitGroupoid X).IsEtaleGroupoid := by
  refine ⟨?_, continuous_id, continuous_id, continuous_id,
    (Homeomorph.refl X).isEmbedding, continuous_fst.continuousOn, ?_⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => ⟨rfl, h⟩,
      fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  · exact (Homeomorph.refl X).isOpenEmbedding.isLocalHomeomorph

lemma essentiallyPrincipal_of_principal {A X : Type*} [TopologicalSpace X]
    {𝒢 : GroupoidData A X} (hPrincipal : 𝒢.Principal) :
    𝒢.EssentiallyPrincipal := by
  intro F _ _ x hx
  apply subset_closure
  refine ⟨hx, ?_⟩
  intro a hr hs
  exact (hPrincipal a (hr.trans hs.symm)).trans (congrArg 𝒢.unit hr)

lemma semidirect_principal_iff {A X : Type*} (G : Type*) [Group G]
    [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A]
    (𝒢 : GroupoidData A X) (hPrincipal : 𝒢.Principal) :
    (semidirect G 𝒢).Principal ↔
      ∀ g : G, g ≠ 1 → ∀ a : A, 𝒢.r a ≠ MulOpposite.op g • 𝒢.s a := by
  constructor
  · intro h g hg a ha
    have he : (a, g) = (𝒢.unit (𝒢.r a), (1 : G)) := h (a, g) ha
    exact hg (congrArg Prod.snd he)
  · intro h
    rintro ⟨a, g⟩ ha
    change 𝒢.r a = MulOpposite.op g • 𝒢.s a at ha
    have hg : g = 1 := by
      by_contra hne
      exact h g hne a ha
    subst g
    have hIso : 𝒢.r a = 𝒢.s a := by
      simpa only [MulOpposite.op_one, one_smul] using ha
    change (a, (1 : G)) = (𝒢.unit (𝒢.r a), (1 : G))
    exact congrArg (fun b : A => (b, (1 : G))) (hPrincipal a hIso)

abbrev ExampleGroup := Multiplicative ℤ

abbrev ExampleSpace := ExampleGroupᵐᵒᵖ

end OMA.Mo239190Proof

open OMA.Mo239190Proof

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · letI : TopologicalSpace ExampleSpace := ⊥
    letI : DiscreteTopology ExampleSpace := ⟨rfl⟩
    letI : MulAction ExampleGroupᵐᵒᵖ ExampleSpace := Monoid.toMulAction ExampleSpace
    have hCompact : LocallyCompactSpace ExampleSpace := by
      constructor
      intro x n hn
      refine ⟨{x}, mem_nhds_discrete.mpr (by simp), ?_, isCompact_singleton⟩
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst y
      exact mem_nhds_discrete.mp hn
    have hPrincipal : (unitGroupoid ExampleSpace).Principal := by
      intro a _
      rfl
    have hFree : FreeAction ExampleGroup ExampleSpace := by
      intro g x h
      change MulOpposite.op g * x = x at h
      have hop : MulOpposite.op g = (1 : ExampleSpace) :=
        mul_right_cancel (h.trans (one_mul x).symm)
      exact MulOpposite.op_injective (hop.trans MulOpposite.op_one.symm)
    have hAction : IsGroupoidAction ExampleGroup (unitGroupoid ExampleSpace) := by
      intro g
      exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    have hSemidirect : (semidirect ExampleGroup (unitGroupoid ExampleSpace)).Principal := by
      apply (semidirect_principal_iff ExampleGroup (unitGroupoid ExampleSpace) hPrincipal).2
      intro g hg a ha
      exact hg (hFree g a ha.symm)
    exact ⟨ExampleSpace, ExampleSpace, ExampleGroup, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, unitGroupoid ExampleSpace,
      inferInstance, unitGroupoid_etale ExampleSpace, hCompact, inferInstance,
      hPrincipal, hFree, hAction, hSemidirect, essentiallyPrincipal_of_principal hSemidirect⟩
  · intro X A G _ _ _ _ _ 𝒢 _ _ hPrincipal _ _
    exact semidirect_principal_iff G 𝒢 hPrincipal
