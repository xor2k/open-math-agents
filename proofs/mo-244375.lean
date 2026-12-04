import OMAStatements.S_mo_244375
open OMA.S_mo_244375
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

universe u v

lemma oma_extensive {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    (F : C ⥤ FintypeCat) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] : FinitaryExtensive C := by
  let T := F ⋙ forget FintypeCat
  constructor
  intro X Y c hc
  apply IsVanKampenColimit.of_mapCocone T
  exact FinitaryExtensive.vanKampen (T.mapCocone c) (isColimitOfPreserves T hc)

abbrev OmaGroup := Multiplicative (ZMod 2)
abbrev OmaAction := Action FintypeCat.{0} OmaGroup

def omaRegular : OmaAction :=
  Action.mk (FintypeCat.of OmaGroup)
    { toFun := fun g => FintypeCat.homMk (fun x => g * x)
      map_one' := by
        apply FintypeCat.hom_ext
        intro x
        exact one_mul x
      map_mul' := by
        intro g h
        apply FintypeCat.hom_ext
        intro x
        exact mul_assoc g h x }

lemma omaRegular_connected : IsConnected omaRegular := by
  let : Nonempty omaRegular.V := ⟨(1 : OmaGroup)⟩
  apply (FintypeCat.Action.isConnected_iff_transitive OmaGroup omaRegular).2
  constructor
  change ∀ x y : OmaGroup, ∃ g : OmaGroup, g * x = y
  intro x y
  refine ⟨y * x⁻¹, ?_⟩
  rw [mul_assoc, inv_mul_cancel, mul_one]

lemma omaRegular_card : 1 < Nat.card ((Action.forget FintypeCat OmaGroup).obj omaRegular) := by
  change 1 < Nat.card (ZMod 2)
  rw [Nat.card_eq_fintype_card, ZMod.card]
  decide

lemma omaAction_decomposes : HasConnectedDecompositions OmaAction := by
  intro X
  obtain ⟨ι, f, g, hcolim, hconn, hfin⟩ := has_decomp_connected_components X
  exact ⟨ι, hfin, f, g, ⟨hcolim⟩, hconn⟩

theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  constructor
  · intro C hC hlim hcolim F hFlim hFcolim hFiso _
    exact oma_extensive F
  · refine ⟨OmaAction, inferInstance, inferInstance, inferInstance,
      Action.forget FintypeCat OmaGroup, inferInstance, inferInstance, inferInstance,
      omaRegular, omaAction_decomposes, omaRegular_connected, omaRegular_card⟩
