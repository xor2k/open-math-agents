import OMAStatements.S_mo_122626
import Mathlib

open CategoryTheory OMA.S_mo_122626

theorem OMA.solution : type_of% @OMA.S_mo_122626.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ E _ A
    refine ⟨fun X => by cases X; simp [compEquivHom, idEquivHom],
      fun f g h => by cases f; cases g; cases h; simp [compEquivHom, Category.assoc], ?_⟩
    intro X g
    have h1 : ∀ (k : G) (hk : k = 1),
        (X.iso k).hom = eqToHom ((congrArg (fun a => (A.pull a).obj X.obj) hk).trans (A.pullOne X.obj)).symm := by
      rintro k rfl; exact X.iso_one
    have h := (X.cocycle g⁻¹ g).symm.trans (h1 _ (inv_mul_cancel g))
    have hinv : (X.iso g).hom ≫ ((A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom ((A.pullMul g⁻¹ g X.obj).symm.trans (by rw [inv_mul_cancel]; exact A.pullOne X.obj))) = 𝟙 X.obj := by
      calc (X.iso g).hom ≫ ((A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom _)
          = ((X.iso g).hom ≫ (A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom (A.pullMul g⁻¹ g X.obj).symm) ≫
              eqToHom ((congrArg (fun a => (A.pull a).obj X.obj) (inv_mul_cancel g)).trans (A.pullOne X.obj)) := by
            simp only [Category.assoc, eqToHom_trans]
        _ = eqToHom _ ≫ eqToHom _ := by rw [h]
        _ = 𝟙 X.obj := by simp
    calc (X.iso g).inv = (X.iso g).inv ≫ 𝟙 X.obj := (Category.comp_id _).symm
      _ = (X.iso g).inv ≫ (X.iso g).hom ≫ ((A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom _) := by rw [← hinv]
      _ = ((X.iso g).inv ≫ (X.iso g).hom) ≫ ((A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom _) := (Category.assoc _ _ _).symm
      _ = (A.pull g).map (X.iso g⁻¹).hom ≫ eqToHom _ := by rw [(X.iso g).inv_hom_id, Category.id_comp]
  · intro G _ E₁ E₂ _ _ A₁ A₂ Φ X Y f g
    change Φ.F.map f.hom ≫ (Φ.F.map (Y.iso g).hom ≫ eqToHom (Φ.eqObj g Y.obj)) =
      (Φ.F.map (X.iso g).hom ≫ eqToHom (Φ.eqObj g X.obj)) ≫ (A₂.pull g).map (Φ.F.map f.hom)
    rw [← Category.assoc, ← Functor.map_comp, f.comm g, Functor.map_comp, Φ.eqMap g f.hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · intro E _ A
    refine ⟨⟨{
      toFun := fun X => X.obj
      invFun := fun e =>
        { obj := e
          iso := fun g => eqToIso (A.pullOne e).symm
          iso_one := rfl
          cocycle := fun g h => by
            cases g; cases h
            change eqToHom (A.pullOne e).symm =
              eqToHom (A.pullOne e).symm ≫ (A.pull 1).map (eqToHom (A.pullOne e).symm) ≫ eqToHom (A.pullMul 1 1 e).symm
            rw [A.pullOneHom]
            simp only [eqToHom_trans, eqToHom_refl, Category.comp_id] }
      left_inv := fun X => by
        cases X with | mk obj iso iso_one cocycle =>
        have hiso : (fun _ : PUnit.{u_1 + 1} => eqToIso (A.pullOne obj).symm) = iso := by
          funext g; cases g; apply Iso.ext; exact iso_one.symm
        subst hiso; rfl
      right_inv := fun _ => rfl }⟩, fun X Y => ⟨{
      toFun := fun f => f.hom
      invFun := fun h =>
        { hom := h
          comm := fun g => by
            cases g
            rw [Y.iso_one, X.iso_one, A.pullOneHom]
            simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
      left_inv := fun f => by cases f; rfl
      right_inv := fun _ => rfl }⟩⟩
  · intro G X _ act h1 hmul
    refine ⟨fun x => ⟨⟨1, h1 x⟩⟩, fun x y => ⟨{
      toFun := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hmul, inv_mul_cancel, h1]⟩
      invFun := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hmul, inv_mul_cancel, h1]⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (inv_inv g)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (inv_inv g) }⟩⟩
