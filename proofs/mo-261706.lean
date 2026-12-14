import OMAStatements.S_mo_261706
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory CategoryTheory.Limits OMA.S_mo_261706

namespace Twisted
noncomputable section
universe u
variable {U R S I : Type u} [CommRing R] [CommRing S] {α : CechCocycle2 U R}

def total (F : I → CocycleTwistedMod U R α) : CocycleTwistedMod U R α where
  fiber x := ∐ fun i => (F i).fiber x
  trans x y := Sigma.mapIso fun i => (F i).trans x y
  trans_refl x := by
    apply Iso.ext
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_mapIso_hom, (F i).trans_refl]
    simp
  trans_cocycle x y z := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, Sigma.ι_mapIso_hom, Category.assoc, Sigma.ι_mapIso_hom,
      ← Category.assoc, (F i).trans_cocycle, Linear.smul_comp, Linear.comp_smul,
      Sigma.ι_mapIso_hom]

def incl (F : I → CocycleTwistedMod U R α) (i : I) : F i ⟶ total F :=
  { app := fun x => Sigma.ι (fun j => (F j).fiber x) i
    comm := fun x y => Sigma.ι_mapIso_hom (fun j => (F j).trans x y) i }

lemma extHom {M N : CocycleTwistedMod U R α} (f g : M ⟶ N)
    (h : ∀ x, f.app x = g.app x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def glued {F : I → CocycleTwistedMod U R α} {P : CocycleTwistedMod U R α}
    (j : ∀ i, F i ⟶ P)
    (h : ∀ x, IsColimit (Cofan.mk (P.fiber x) (fun i => (j i).app x) :
      Cofan (fun i => (F i).fiber x))) : IsColimit (Cofan.mk P j) := by
  let d (t : Cofan F) (x : U) := Cofan.IsColimit.desc (h x) (fun i => (t.inj i).app x)
  have fac (t : Cofan F) (x : U) (i : I) : (j i).app x ≫ d t x = (t.inj i).app x :=
    Cofan.IsColimit.fac (h x) (fun k => (t.inj k).app x) i
  refine Cofan.IsColimit.mk _ (fun t => { app := d t, comm := ?_ }) ?_ ?_
  · intro x y
    apply Cofan.IsColimit.hom_ext (h x)
    intro i
    change (j i).app x ≫ _ = (j i).app x ≫ (P.trans x y).hom ≫ d t y
    rw [← Category.assoc, fac, (t.inj i).comm, ← Category.assoc, (j i).comm,
      Category.assoc, fac]
  · intro t i
    exact extHom _ _ (fun x => fac t x i)
  · intro t m hm
    apply extHom
    intro x
    apply Cofan.IsColimit.hom_ext (h x)
    intro i
    change (j i).app x ≫ m.app x = (j i).app x ≫ d t x
    rw [fac]
    exact congrArg (fun f : F i ⟶ t.pt => f.app x) (hm i)

def universal (F : I → CocycleTwistedMod U R α) : IsColimit (Cofan.mk (total F) (incl F)) :=
  glued (incl F) fun x => coproductIsCoproduct (fun i => (F i).fiber x)

lemma conservative (α : CechCocycle2 U R) : (untwistEval U R α).ReflectsIsomorphisms := by
  constructor
  intro M N f hf
  let g : ∀ x, N.fiber x ⟶ M.fiber x := inv ((untwistEval U R α).map f)
  have l (x : U) : f.app x ≫ g x = 𝟙 (M.fiber x) :=
    congrFun (IsIso.hom_inv_id ((untwistEval U R α).map f)) x
  have r (x : U) : g x ≫ f.app x = 𝟙 (N.fiber x) :=
    congrFun (IsIso.inv_hom_id ((untwistEval U R α).map f)) x
  refine ⟨⟨{ app := g, comm := ?_ }, extHom _ _ l, extHom _ _ r⟩⟩
  intro x y
  calc
    g x ≫ (M.trans x y).hom =
        g x ≫ (M.trans x y).hom ≫ f.app y ≫ g y := by rw [l, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc (M.trans x y).hom, ← f.comm, Category.assoc,
        ← Category.assoc, r, Category.id_comp]

lemma existsSums (α : CechCocycle2 U R) (I : Type u) :
    HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) := by
  constructor
  intro K
  let F := K.obj ∘ Discrete.mk
  haveI : HasColimit (Discrete.functor F) := ⟨⟨⟨_, universal F⟩⟩⟩
  exact hasColimit_of_iso Discrete.natIsoFunctor

def pointwise (F : I → CocycleTwistedMod U R α) :
    IsColimit (Cofan.mk ((untwistEval U R α).obj (total F))
      (fun i => (untwistEval U R α).map (incl F i)) :
        Cofan (fun i => (untwistEval U R α).obj (F i))) := by
  refine Cofan.IsColimit.mk _ (fun t x =>
    Sigma.desc (f := fun i => (F i).fiber x) (fun i => t.inj i x)) ?_ ?_
  · intro t i
    funext x
    exact Sigma.ι_desc (fun k => t.inj k x) i
  · intro t m hm
    funext x
    apply Sigma.hom_ext
    intro i
    exact Eq.trans (congrFun (hm i) x) (Sigma.ι_desc (fun k => t.inj k x) i).symm

lemma preserve (α : CechCocycle2 U R) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (untwistEval U R α) := by
  refine @preservesColimitsOfShape_of_discrete _ _ _ _ I _ ?_
  intro F
  exact preservesColimit_of_preserves_colimit_cocone (universal F)
    ((isColimitMapCoconeCofanMkEquiv (untwistEval U R α) F (incl F)).symm (pointwise F))

lemma push (ρ : R →+* S) (α : CechCocycle2 U R) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (twistedPushforward ρ α) := by
  refine @preservesColimitsOfShape_of_discrete _ _ _ _ I _ ?_
  intro F
  let G := twistedPushforward ρ α
  apply preservesColimit_of_preserves_colimit_cocone (universal F)
  refine (isColimitMapCoconeCofanMkEquiv G F (incl F)).symm ?_
  apply glued (F := fun i => G.obj (F i))
  intro x
  exact isColimitCofanMkObjOfIsColimit (ModuleCat.restrictScalars ρ)
    (fun i => (F i).fiber x) _ (coproductIsCoproduct _)

end
end Twisted

theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y V W _ _ _ _ I _ _ F H G K _ _ _ _ e
    obtain ⟨e⟩ := e
    haveI : ReflectsColimitsOfShape (Discrete I) G :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    haveI : PreservesColimitsOfShape (Discrete I) (F ⋙ G) :=
      preservesColimitsOfShape_of_natIso e.symm
    haveI : PreservesColimitsOfShape (Discrete I) F :=
      preservesColimitsOfShape_of_reflects_of_preserves F G
    refine ⟨inferInstance, inferInstance, fun f => ?_⟩
    change IsIso (sigmaComparison F f)
    infer_instance
  · intro R S A B _ _ _ _ φ ηR ηS ψ I h
    exact ⟨inferInstance, inferInstance,
      ⟨(ModuleCat.restrictScalarsComp' ηR ψ (ψ.comp ηR) rfl).symm ≪≫
        ModuleCat.restrictScalarsComp' φ ηS (ψ.comp ηR) h⟩, inferInstance⟩
  · intro U R S _ _ ρ α I
    exact ⟨Twisted.conservative α, ⟨Twisted.existsSums α I⟩, Twisted.preserve α I,
      ⟨Iso.refl _⟩, Twisted.push ρ α I⟩
