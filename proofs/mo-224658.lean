import OMAStatements.S_mo_224658
open OMA.S_mo_224658
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_224658.main := by
  intro C D _ _ R f g e
  let r : Aut g → Aut f := fun a => (e.trans (R.mapIso a)).trans e.symm
  refine ⟨r, ?_, ?_, ?_⟩
  · intro a
    constructor
    · change ((e.hom ≫ R.map a.hom) ≫ e.inv) ≫ e.hom = e.hom ≫ R.map a.hom
      simp [Category.assoc]
    · intro b hb
      apply Iso.ext
      calc
        b.hom = (b.hom ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        _ = (e.hom ≫ R.map a.hom) ≫ e.inv := by rw [hb]
        _ = (r a).hom := rfl
  · apply Iso.ext
    simp [r]
  · intro a b
    apply Iso.ext
    change (e.hom ≫ R.map (a.hom ≫ b.hom)) ≫ e.inv =
      ((e.hom ≫ R.map a.hom) ≫ e.inv) ≫ ((e.hom ≫ R.map b.hom) ≫ e.inv)
    simp [Category.assoc]
