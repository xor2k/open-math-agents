import OMAStatements.S_mo_303408

open OMA.S_mo_303408

namespace OMA.P303408

open CategoryTheory

section one

variable {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
  {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
  {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX)

theorem transpose (M : X) : fs'.map (comparison adj adj' α M) ≫ adj'.counit.app (aX.obj M) =
    α.app (fd.obj M) ≫ aX.map (adj.counit.app M) := by
  have h : comparison adj adj' α M =
      adj'.homEquiv _ _ (α.app (fd.obj M) ≫ aX.map (adj.counit.app M)) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp]
    rfl
  rw [h]
  exact (Adjunction.homEquiv_counit ..).symm.trans ((adj'.homEquiv _ _).symm_apply_apply _)

theorem inj {A : Y'} {B : X'} {a b : A ⟶ fd'.obj B}
    (h : fs'.map a ≫ adj'.counit.app B = fs'.map b ≫ adj'.counit.app B) : a = b := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h]

theorem natural {M N : X} (u : M ⟶ N) :
    aY.map (fd.map u) ≫ comparison adj adj' α N = comparison adj adj' α M ≫ fd'.map (aX.map u) := by
  apply inj adj'
  have h1 : fs'.map (aY.map (fd.map u)) ≫ α.app (fd.obj N) = α.app (fd.obj M) ≫ aX.map (fs.map (fd.map u)) :=
    α.naturality (fd.map u)
  have h2 : fs.map (fd.map u) ≫ adj.counit.app N = adj.counit.app M ≫ u := adj.counit_naturality u
  have h3 : fs'.map (fd'.map (aX.map u)) ≫ adj'.counit.app (aX.obj N) = adj'.counit.app (aX.obj M) ≫ aX.map u :=
    adj'.counit_naturality (aX.map u)
  rw [Functor.map_comp, Category.assoc, transpose, ← Category.assoc, h1, Category.assoc, ← Functor.map_comp, h2,
    Functor.map_comp, ← Category.assoc, ← transpose adj adj' α M, Functor.map_comp, Category.assoc, Category.assoc, h3]

end one

section two

variable {X Y Z : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adjf : fs ⊣ fd) {gs : Z ⥤ Y} {gd : Y ⥤ Z} (adjg : gs ⊣ gd)
    {hs : Z ⥤ X} {hd : X ⥤ Z} (adjh : hs ⊣ hd) (ε : gs ⋙ fs ≅ hs)

theorem direct (M : X) : fs.map (gs.map ((directIso adjf adjg adjh ε).hom.app M)) ≫
    fs.map (adjg.counit.app (fd.obj M)) ≫ adjf.counit.app M = ε.hom.app (hd.obj M) ≫ adjh.counit.app M := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit (adjh.ofNatIsoLeft ε.symm) (adjg.comp adjf) M
  have h1 : (adjg.comp adjf).counit.app M = fs.map (adjg.counit.app (fd.obj M)) ≫ adjf.counit.app M :=
    Adjunction.comp_counit_app adjg adjf M
  rw [h1] at h
  exact h

end two

end OMA.P303408

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_303408.main := by
  intro X Y Z X' Y' Z' _ _ _ _ _ _ aX aY aZ fs fd adjf fs' fd' adjf' α
  refine ⟨fun M N u => OMA.P303408.natural adjf adjf' α u, fun b => ⟨fun h M => ?_, fun h M => ?_⟩, ?_, ?_⟩
  · exact OMA.P303408.inj adjf' ((h M).trans (OMA.P303408.transpose adjf adjf' α M).symm)
  · rw [h M]
    exact OMA.P303408.transpose adjf adjf' α M
  · intro W W' _ _ aW T T' τ M N u
    have h : aX.map (T.map u) ≫ τ.app N = τ.app M ≫ T'.map (aW.map u) := τ.naturality u
    rw [← Category.assoc, OMA.P303408.natural, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]
  · intro gs gd adjg gs' gd' adjg' hs hd adjh hs' hd' adjh' ε ε' αg αh H M
    apply OMA.P303408.inj adjg'
    apply OMA.P303408.inj adjf'
    have l1 : fs'.map (gs'.map (comparison adjh adjh' αh M)) ≫ ε'.hom.app (hd'.obj (aX.obj M)) =
        ε'.hom.app (aZ.obj (hd.obj M)) ≫ hs'.map (comparison adjh adjh' αh M) :=
      ε'.hom.naturality (comparison adjh adjh' αh M)
    have r1 : gs'.map (gd'.map (comparison adjf adjf' α M)) ≫ adjg'.counit.app (fd'.obj (aX.obj M)) =
        adjg'.counit.app (aY.obj (fd.obj M)) ≫ comparison adjf adjf' α M :=
      adjg'.counit_naturality (comparison adjf adjf' α M)
    have r2 : gs'.map (aZ.map ((directIso adjf adjg adjh ε).hom.app M)) ≫ αg.app (gd.obj (fd.obj M)) =
        αg.app (hd.obj M) ≫ aY.map (gs.map ((directIso adjf adjg adjh ε).hom.app M)) :=
      αg.naturality ((directIso adjf adjg adjh ε).hom.app M)
    have r3 : fs'.map (aY.map (gs.map ((directIso adjf adjg adjh ε).hom.app M) ≫ adjg.counit.app (fd.obj M))) ≫
        α.app (fd.obj M) = α.app (gs.obj (hd.obj M)) ≫
          aX.map (fs.map (gs.map ((directIso adjf adjg adjh ε).hom.app M) ≫ adjg.counit.app (fd.obj M))) :=
      α.naturality (gs.map ((directIso adjf adjg adjh ε).hom.app M) ≫ adjg.counit.app (fd.obj M))
    have left : fs'.map (gs'.map (comparison adjh adjh' αh M ≫ (directIso adjf' adjg' adjh' ε').hom.app (aX.obj M)) ≫
        adjg'.counit.app (fd'.obj (aX.obj M))) ≫ adjf'.counit.app (aX.obj M) =
        fs'.map (αg.app (hd.obj M)) ≫ α.app (gs.obj (hd.obj M)) ≫ aX.map (ε.hom.app (hd.obj M) ≫ adjh.counit.app M) := by
      calc _ = fs'.map (gs'.map (comparison adjh adjh' αh M)) ≫
            fs'.map (gs'.map ((directIso adjf' adjg' adjh' ε').hom.app (aX.obj M))) ≫
              fs'.map (adjg'.counit.app (fd'.obj (aX.obj M))) ≫ adjf'.counit.app (aX.obj M) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = (fs'.map (gs'.map (comparison adjh adjh' αh M)) ≫ ε'.hom.app (hd'.obj (aX.obj M))) ≫
              adjh'.counit.app (aX.obj M) := by
            rw [OMA.P303408.direct, Category.assoc]
        _ = ε'.hom.app (aZ.obj (hd.obj M)) ≫ αh.app (hd.obj M) ≫ aX.map (adjh.counit.app M) := by
            rw [l1, Category.assoc, OMA.P303408.transpose]
        _ = _ := by
            rw [← Category.assoc, H]
            simp only [Functor.map_comp, Category.assoc]
    have right : fs'.map (gs'.map (aZ.map ((directIso adjf adjg adjh ε).hom.app M) ≫
        comparison adjg adjg' αg (fd.obj M) ≫ gd'.map (comparison adjf adjf' α M)) ≫
          adjg'.counit.app (fd'.obj (aX.obj M))) ≫ adjf'.counit.app (aX.obj M) =
        fs'.map (αg.app (hd.obj M)) ≫ α.app (gs.obj (hd.obj M)) ≫ aX.map (ε.hom.app (hd.obj M) ≫ adjh.counit.app M) := by
      have e : gs'.map (aZ.map ((directIso adjf adjg adjh ε).hom.app M) ≫
          comparison adjg adjg' αg (fd.obj M) ≫ gd'.map (comparison adjf adjf' α M)) ≫
            adjg'.counit.app (fd'.obj (aX.obj M)) =
          αg.app (hd.obj M) ≫ aY.map (gs.map ((directIso adjf adjg adjh ε).hom.app M) ≫ adjg.counit.app (fd.obj M)) ≫
            comparison adjf adjf' α M := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, r1,
          ← Category.assoc (gs'.map (comparison adjg adjg' αg (fd.obj M))), OMA.P303408.transpose, Category.assoc,
          ← Category.assoc, r2, Functor.map_comp, Category.assoc, Category.assoc]
      rw [e, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, OMA.P303408.transpose,
        ← Category.assoc (fs'.map (aY.map _)), r3, Category.assoc, ← Functor.map_comp, Functor.map_comp fs, Category.assoc,
        OMA.P303408.direct]
    exact left.trans right.symm
