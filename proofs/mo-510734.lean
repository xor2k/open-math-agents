import OMAStatements.S_mo_510734
import Mathlib

open OMA.S_mo_510734
open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_510734

lemma faithful_of_hasMonicUnit {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (h : HasMonicUnit F) : F.Faithful := by
  constructor
  intro a b f g hfg
  let X : C ⥤ Type u := coyoneda.obj (Opposite.op a)
  let Y : D ⥤ Type u := F.lan.obj X
  let η : X ⟶ F ⋙ Y := F.lanUnit.app X
  let : Mono (η.app b) := h X b
  have hm : (F ⋙ Y).map f = (F ⋙ Y).map g := by
    change Y.map (F.map f) = Y.map (F.map g)
    rw [hfg]
  have he : X.map f ≫ η.app b = X.map g ≫ η.app b := by
    rw [η.naturality f, η.naturality g, hm]
  have hx : X.map f = X.map g := (cancel_mono (η.app b)).mp he
  have hi := congrArg (fun k : X.obj a ⟶ X.obj b => k (show X.obj a from 𝟙 a)) hx
  change 𝟙 a ≫ f = 𝟙 a ≫ g at hi
  simpa only [Category.id_comp] using hi

lemma hasMonicUnit_discrete {A D : Type u} [SmallCategory D]
    (F : Discrete A ⥤ D) : HasMonicUnit F := by
  intro X c
  let G : D ⥤ Type u :=
    (CategoryTheory.Functor.const D).obj (Σ i : Discrete A, X.obj i)
  let β : X ⟶ F ⋙ G :=
    Discrete.natTrans (fun i => TypeCat.ofHom (Sigma.mk i))
  let : Mono (β.app c) := by
    apply (mono_iff_injective _).mpr
    change Function.Injective (Sigma.mk (β := fun i : Discrete A => X.obj i) c)
    exact sigma_mk_injective
  exact mono_of_mono_fac
    (CategoryTheory.Functor.descOfIsLeftKanExtension_fac_app
      (F.lan.obj X) (F.lanUnit.app X) G β c)

end OMA.S_mo_510734

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ F
    constructor
    · rintro ⟨hfull, hfaithful⟩ X c
      let : F.Full := hfull
      let : F.Faithful := hfaithful
      let : IsIso ((F.lanUnit.app X).app c) := inferInstance
      infer_instance
    · exact faithful_of_hasMonicUnit F
  · let F : Discrete WalkingSpan ⥤ WalkingSpan :=
      Discrete.functor (fun c : WalkingSpan => c)
    refine ⟨Discrete WalkingSpan, WalkingSpan, inferInstance, inferInstance, F,
      hasMonicUnit_discrete F, ?_⟩
    intro h
    let : F.Full := h
    let a : Discrete WalkingSpan := Discrete.mk WalkingSpan.zero
    let b : Discrete WalkingSpan := Discrete.mk WalkingSpan.left
    have f : F.obj a ⟶ F.obj b := WalkingSpan.Hom.fst
    obtain ⟨g, _⟩ := F.map_surjective (X := a) (Y := b) f
    have he : WalkingSpan.zero = WalkingSpan.left := Discrete.eq_of_hom g
    cases he
  · let F : WalkingSpan ⥤ Discrete Unit :=
      (CategoryTheory.Functor.const WalkingSpan).obj (Discrete.mk ())
    refine ⟨WalkingSpan, Discrete Unit, inferInstance, inferInstance, F, ?_, ?_⟩
    · constructor
      intro a b f g _
      exact Subsingleton.elim f g
    · intro h
      let k : Bool ⟶ Unit := TypeCat.ofHom (fun _ : Bool => ())
      let X : WalkingSpan ⥤ Type := span k k
      let Y : Discrete Unit ⥤ Type := F.lan.obj X
      let η : X ⟶ F ⋙ Y := F.lanUnit.app X
      have hn := η.naturality WalkingSpan.Hom.fst
      change X.map WalkingSpan.Hom.fst ≫ η.app WalkingSpan.left =
        η.app WalkingSpan.zero ≫ Y.map (𝟙 (F.obj WalkingSpan.zero)) at hn
      rw [Y.map_id, Category.comp_id] at hn
      let : Mono (η.app WalkingSpan.zero) := h X WalkingSpan.zero
      have hm : Mono (X.map WalkingSpan.Hom.fst) := mono_of_mono_fac hn
      have hk : Mono k := hm
      have he : k false = k true := rfl
      have hbool : false = true := (mono_iff_injective k).mp hk he
      cases hbool
