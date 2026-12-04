import OMAStatements.S_mo_294535

open OMA.S_mo_294535
open CategoryTheory CategoryTheory.Limits

universe w

namespace OMA.Mo294535

def singletonCofan (X : Type w) : Cofan (fun _ : X => (PUnit.{w+1} : Type w)) :=
  Cofan.mk X (fun x => TypeCat.ofHom (fun _ => x))

def singletonCofanIsColimit (X : Type w) : IsColimit (singletonCofan X) := by
  refine ⟨fun s => TypeCat.ofHom (fun x => s.ι.app ⟨x⟩ PUnit.unit), ?_, ?_⟩
  · intro s j
    ext x
    cases x
    rfl
  · intro s m hm
    ext x
    exact congrArg (fun f => f PUnit.unit) (hm ⟨x⟩)

lemma constantSingletonIsTerminal
    {C : Type w} [Category.{w} C] (J : GrothendieckTopology C) :
    Nonempty (IsTerminal ((constantSheaf J (Type w)).obj (PUnit.{w+1} : Type w))) :=
  ⟨IsTerminal.isTerminalObj (presheafToSheaf J (Type w)) _
    (IsTerminal.isTerminalObj (Functor.const Cᵒᵖ) _ Types.isTerminalPUnit)⟩

end OMA.Mo294535

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  let G := constantSheaf K (Type _)
  let H := constantSheaf J (Type _)
  let c := OMA.Mo294535.singletonCofan X
  let cF := F.mapCocone (G.mapCocone c)
  let cH := H.mapCocone c
  obtain ⟨terminalG⟩ := OMA.Mo294535.constantSingletonIsTerminal K
  obtain ⟨terminalH⟩ := OMA.Mo294535.constantSingletonIsTerminal J
  have terminalF := IsTerminal.isTerminalObj F _ terminalG
  let e : (Discrete.functor (fun _ : X => (PUnit : _)) ⋙ G) ⋙ F ≅
      Discrete.functor (fun _ : X => (PUnit : _)) ⋙ H :=
    NatIso.ofComponents (fun _ => terminalF.uniqueUpToIso terminalH) (by
      intro i j f
      exact terminalH.hom_ext _ _)
  have hc := OMA.Mo294535.singletonCofanIsColimit X
  have hcF : IsColimit cF := isColimitOfPreserves F (isColimitOfPreserves G hc)
  have hcH : IsColimit cH := isColimitOfPreserves H hc
  exact ⟨(colimit.isoColimitCocone ⟨cF, hcF⟩).symm ≪≫
    HasColimit.isoOfNatIso e ≪≫ colimit.isoColimitCocone ⟨cH, hcH⟩⟩
