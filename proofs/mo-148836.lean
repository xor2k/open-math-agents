import OMAStatements.S_mo_148836
import Mathlib

namespace OMAH148836
open CategoryTheory Idempotents

variable {A B : Type*} [Category* A] [Category* B]

def Phi (F : A ⥤ B) : Karoubi A ⥤ Karoubi B where
  obj P := ⟨F.obj P.X, F.map P.p, by
    show F.map P.p ≫ F.map P.p = F.map P.p
    rw [← F.map_comp, P.idem]⟩
  map f := ⟨F.map f.f, by
    show F.map _ ≫ F.map f.f ≫ F.map _ = F.map f.f
    rw [← F.map_comp, ← F.map_comp, f.comm]⟩
  map_id P := by ext; simp
  map_comp f g := by ext; simp

theorem Phi_obj_p (F : A ⥤ B) (P : Karoubi A) : ((Phi F).obj P).p = F.map P.p := rfl

theorem isEquiv (F : A ⥤ B) (hF : F.FullyFaithful)
    (hret : ∀ Y : B, ∃ a : A, Nonempty (Retract Y (F.obj a))) :
    (Phi F).IsEquivalence where
  faithful := by
    constructor
    intro P Q f g h
    ext
    apply hF.map_injective
    exact congrArg Karoubi.Hom.f h
  full := by
    constructor
    intro P Q g
    let f0 : F.obj P.X ⟶ F.obj Q.X := g.f
    have hc : F.map P.p ≫ f0 ≫ F.map Q.p = f0 := g.comm
    have hf0 : F.map (hF.preimage f0) = f0 := hF.map_preimage f0
    refine ⟨⟨hF.preimage f0, ?_⟩, ?_⟩
    · apply hF.map_injective
      rw [Functor.map_comp, Functor.map_comp, hf0]
      exact hc
    · ext; exact hf0
  essSurj := by
    constructor
    intro Y
    obtain ⟨a, ⟨R⟩⟩ := hret Y.X
    have he : F.map (hF.preimage (R.r ≫ Y.p ≫ R.i)) = R.r ≫ Y.p ≫ R.i := hF.map_preimage _
    let P : Karoubi A := ⟨a, hF.preimage (R.r ≫ Y.p ≫ R.i), by
      apply hF.map_injective
      simp only [Functor.map_comp, he, Category.assoc, Retract.retract_assoc, Karoubi.idem_assoc]⟩
    have h1 : (R.r ≫ Y.p ≫ R.i) ≫ (R.r ≫ Y.p) ≫ Y.p = R.r ≫ Y.p := by simp
    have h2 : Y.p ≫ (Y.p ≫ R.i) ≫ R.r ≫ Y.p ≫ R.i = Y.p ≫ R.i := by simp
    have h3 : (R.r ≫ Y.p) ≫ Y.p ≫ R.i = R.r ≫ Y.p ≫ R.i := by simp
    have h4 : (Y.p ≫ R.i) ≫ R.r ≫ Y.p = Y.p := by simp
    refine ⟨P, ⟨{ hom := ⟨R.r ≫ Y.p, ?_⟩, inv := ⟨Y.p ≫ R.i, ?_⟩, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    all_goals (try ext)
    all_goals simp only [P, he, Phi_obj_p, Karoubi.comp_f, Karoubi.id_f]
    · exact h1
    · exact h2
    · exact h3
    · exact h4


theorem typeIdem : IsIdempotentComplete (Type u) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

end OMAH148836

open CategoryTheory Idempotents OMA.S_mo_148836 in
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  let G : C ⥤ KaroubiEnvelope C :=
    ObjectProperty.lift _ yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)
  have hG : G.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful G
  have hret : ∀ Y : (KaroubiEnvelope C)ᵒᵖ, ∃ a : Cᵒᵖ, Nonempty (Retract Y (G.op.obj a)) := by
    intro Y
    obtain ⟨c, ⟨R⟩⟩ := Y.unop.property
    let R' : Retract Y.unop (G.obj c) :=
      ⟨ObjectProperty.homMk R.i, ObjectProperty.homMk R.r,
        ObjectProperty.hom_ext _ R.retract⟩
    exact ⟨Opposite.op c, ⟨R'.op⟩⟩
  have := OMAH148836.typeIdem
  have := OMAH148836.isEquiv G.op hG.op hret
  exact ⟨(karoubiUniversal _ (Type _)).trans
    ((Equivalence.congrLeft (OMAH148836.Phi G.op).asEquivalence).trans
      (karoubiUniversal _ (Type _)).symm) |>.symm⟩
