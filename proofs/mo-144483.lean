import OMAStatements.S_mo_144483

namespace OMA.Disproof_mo_144483

open CategoryTheory CategoryTheory.Limits MonoidalCategory

private abbrev V : Type := Discrete ℤˣ

private instance : SymmetricCategory V where
  symmetry _ _ := Subsingleton.elim _ _

private def invTensorLeft (X : V) : V ⥤ V :=
  tensorLeft (Discrete.mk X.as⁻¹)

private def tensorLeftAdj (X : V) : tensorLeft X ⊣ invTensorLeft X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z =>
        { toFun := fun f =>
            Discrete.eqToHom (by
              have h := Discrete.eq_of_hom f
              change X.as * Y.as = Z.as at h
              change Y.as = X.as⁻¹ * Z.as
              rw [← h, inv_mul_cancel_left])
          invFun := fun g =>
            Discrete.eqToHom (by
              have h := Discrete.eq_of_hom g
              change Y.as = X.as⁻¹ * Z.as at h
              change X.as * Y.as = Z.as
              rw [h, mul_inv_cancel_left])
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private instance : MonoidalClosed V where
  closed X :=
    { rightAdj := invTensorLeft X
      adj := tensorLeftAdj X }

private def unitEnriched : EnrichedCategory.{0, 0, 0} V Unit where
  Hom _ _ := Discrete.mk 1
  id _ := 𝟙 _
  comp _ _ _ := Discrete.eqToHom (mul_one (1 : ℤˣ))
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

private def unitCat : EnrichedCat.{0, 0, 0} V :=
  ⟨Unit, unitEnriched⟩

private def boolVal (g : ℤˣ) : Bool → ℤˣ
  | false => 1
  | true => -g

private def boolEnriched (g : ℤˣ) : EnrichedCategory.{0, 0, 0} V Bool where
  Hom a b := Discrete.mk ((boolVal g a)⁻¹ * boolVal g b)
  id a := Discrete.eqToHom (by
    change (1 : ℤˣ) = (boolVal g a)⁻¹ * boolVal g a
    exact (inv_mul_cancel (boolVal g a)).symm)
  comp a b c := Discrete.eqToHom (by
    change ((boolVal g a)⁻¹ * boolVal g b) * ((boolVal g b)⁻¹ * boolVal g c) =
      (boolVal g a)⁻¹ * boolVal g c
    rw [mul_assoc, ← mul_assoc (boolVal g b), mul_inv_cancel, one_mul])
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

private def boolCat (g : ℤˣ) : EnrichedCat.{0, 0, 0} V :=
  ⟨Bool, boolEnriched g⟩

private def constFunctor (g : ℤˣ) (b : Bool) : unitCat ⟶ boolCat g where
  obj _ := b
  map _ _ := Discrete.eqToHom (by
    change (1 : ℤˣ) = (boolVal g b)⁻¹ * boolVal g b
    exact (inv_mul_cancel (boolVal g b)).symm)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

private theorem neg_units_int_ne (g : ℤˣ) : g ≠ -g := by
  intro h
  have hval : (g : ℤ) = -(g : ℤ) := congrArg Units.val h
  have hzero : (g : ℤ) = 0 := by omega
  exact g.ne_zero hzero

end OMA.Disproof_mo_144483

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144483.main) := by
  intro hMain
  haveI : CategoryTheory.Limits.HasColimitsOfSize.{0, 0}
      (CategoryTheory.EnrichedCat.{0, 0, 0} OMA.Disproof_mo_144483.V) :=
    hMain OMA.Disproof_mo_144483.V
  open CategoryTheory CategoryTheory.Limits OMA.Disproof_mo_144483 in
  let D : EnrichedCat.{0, 0, 0} V := unitCat ⨿ unitCat
  let x : D := (coprod.inl : unitCat ⟶ D).obj ()
  let y : D := (coprod.inr : unitCat ⟶ D).obj ()
  let g : ℤˣ := (D.str.Hom x y).as
  let F : D ⟶ boolCat g := coprod.desc (constFunctor g false) (constFunctor g true)
  have hFx : F.obj x = false := by
    have h := congrArg (fun (K : unitCat ⟶ boolCat g) => K.obj ())
      (coprod.inl_desc (constFunctor g false) (constFunctor g true))
    exact h
  have hFy : F.obj y = true := by
    have h := congrArg (fun (K : unitCat ⟶ boolCat g) => K.obj ())
      (coprod.inr_desc (constFunctor g false) (constFunctor g true))
    exact h
  have hmap : D.str.Hom x y ⟶ (boolCat g).str.Hom (F.obj x) (F.obj y) := F.map x y
  have heq : (D.str.Hom x y).as = ((boolCat g).str.Hom (F.obj x) (F.obj y)).as :=
    Discrete.eq_of_hom hmap
  rw [hFx, hFy] at heq
  change g = (1 : ℤˣ)⁻¹ * (-g) at heq
  rw [inv_one, one_mul] at heq
  exact neg_units_int_ne g heq
