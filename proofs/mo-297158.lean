import OMAStatements.S_mo_297158
import Mathlib.AlgebraicGeometry.Cover.Directed

open OMA.S_mo_297158
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace OMA.Mo297158

universe u

lemma spec_limit_hom_ext {I : Type u} [SmallCategory I]
    (R : I ⥤ CommRingCat.{u}) {A : CommRingCat.{u}}
    {f g : Spec (limit R) ⟶ Spec A}
    (h : ∀ i, Spec.map (limit.π R i) ≫ f = Spec.map (limit.π R i) ≫ g) :
    f = g := by
  have hp : Spec.preimage f = Spec.preimage g := by
    apply limit.hom_ext
    intro i
    simpa only [Spec.preimage_comp, Spec.preimage_map] using
      congrArg (fun t : Spec (R.obj i) ⟶ Spec A => Spec.preimage t) (h i)
  calc
    f = Spec.map (Spec.preimage f) := (Spec.map_preimage f).symm
    _ = Spec.map (Spec.preimage g) := congrArg (fun a => Spec.map a) hp
    _ = g := Spec.map_preimage g

lemma spec_limit_lift_unique {I : Type u} [SmallCategory I]
    (R : I ⥤ CommRingCat.{u}) (A : CommRingCat.{u})
    (g : ∀ i, Spec (R.obj i) ⟶ Spec A)
    (hg : ∀ (i j : I) (f : i ⟶ j), Spec.map (R.map f) ≫ g i = g j) :
    ∃! h : Spec (limit R) ⟶ Spec A, ∀ i, Spec.map (limit.π R i) ≫ h = g i := by
  let c : Cone R :=
    { pt := A
      π :=
        { app := fun i => Spec.preimage (g i)
          naturality := by
            intro i j f
            change 𝟙 A ≫ Spec.preimage (g j) = Spec.preimage (g i) ≫ R.map f
            simpa only [Category.id_comp, Spec.preimage_comp, Spec.preimage_map] using
              (congrArg (fun t : Spec (R.obj j) ⟶ Spec A => Spec.preimage t)
                (hg i j f)).symm } }
  let h : Spec (limit R) ⟶ Spec A := Spec.map (limit.lift R c)
  have hh (i : I) : Spec.map (limit.π R i) ≫ h = g i := by
    change Spec.map (limit.π R i) ≫ Spec.map (limit.lift R c) = g i
    rw [← Spec.map_comp, limit.lift_π]
    exact Spec.map_preimage (g i)
  refine ⟨h, hh, ?_⟩
  intro k hk
  apply spec_limit_hom_ext R
  intro i
  exact (hk i).trans (hh i).symm

end OMA.Mo297158

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_297158.main := by
  intro X
  constructor
  · intro hX I instI R g hg
    let _ : IsAffine X := hX
    let A : CommRingCat := X.presheaf.obj (op ⊤)
    let e : X ≅ Spec A := X.isoSpec
    let g' (i : I) : Spec (R.obj i) ⟶ Spec A := g i ≫ e.hom
    have hg' (i j : I) (f : i ⟶ j) : Spec.map (R.map f) ≫ g' i = g' j := by
      change Spec.map (R.map f) ≫ (g i ≫ e.hom) = g j ≫ e.hom
      rw [← Category.assoc, hg i j f]
    obtain ⟨h, hh, huniq⟩ := OMA.Mo297158.spec_limit_lift_unique R A g' hg'
    refine ⟨h ≫ e.inv, ?_, ?_⟩
    · intro i
      rw [← Category.assoc, hh i]
      simp only [g', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · intro k hk
      apply (cancel_mono e.hom).1
      have hk' : k ≫ e.hom = h := huniq _ (by
        intro i
        change Spec.map (limit.π R i) ≫ (k ≫ e.hom) = g i ≫ e.hom
        rw [← Category.assoc, hk i])
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hk'
  · intro hX
    let 𝒰 := X.directedAffineCover
    let D := 𝒰.functorOfLocallyDirected
    let R : 𝒰.I₀ᵒᵖ ⥤ CommRingCat := D.op ⋙ Scheme.Γ
    let _ : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i =>
      (show X.affineOpens from i).property
    let e (i : 𝒰.I₀) : 𝒰.X i ≅ Spec (R.obj (op i)) := (𝒰.X i).isoSpec
    have e_inv {i j : 𝒰.I₀} (f : i ⟶ j) :
        Spec.map (R.map f.op) ≫ (e j).inv = (e i).inv ≫ 𝒰.trans f :=
      Scheme.isoSpec_inv_naturality (𝒰.trans f)
    have e_hom {i j : 𝒰.I₀} (f : i ⟶ j) :
        (e i).hom ≫ Spec.map (R.map f.op) = 𝒰.trans f ≫ (e j).hom :=
      Scheme.isoSpec_hom_naturality (𝒰.trans f)
    let g (i : 𝒰.I₀ᵒᵖ) : Spec (R.obj i) ⟶ X :=
      (e (unop i)).inv ≫ 𝒰.f (unop i)
    have hg (i j : 𝒰.I₀ᵒᵖ) (f : i ⟶ j) : Spec.map (R.map f) ≫ g i = g j := by
      change Spec.map (R.map f.unop.op) ≫ ((e (unop i)).inv ≫ 𝒰.f (unop i)) =
        (e (unop j)).inv ≫ 𝒰.f (unop j)
      rw [← Category.assoc, e_inv f.unop, Category.assoc, 𝒰.trans_map f.unop]
    obtain ⟨h, hh, _⟩ := hX (𝒰.I₀ᵒᵖ) R g hg
    let s (i : 𝒰.I₀) : 𝒰.X i ⟶ Spec (limit R) :=
      (e i).hom ≫ Spec.map (limit.π R (op i))
    have hs {i j : 𝒰.I₀} (f : i ⟶ j) : 𝒰.trans f ≫ s j = s i := by
      change 𝒰.trans f ≫ ((e j).hom ≫ Spec.map (limit.π R (op j))) =
        (e i).hom ≫ Spec.map (limit.π R (op i))
      rw [← Category.assoc, ← e_hom f, Category.assoc, ← Spec.map_comp, limit.w R f.op]
    let k : X ⟶ Spec (limit R) := 𝒰.glueMorphismsOfLocallyDirected s hs
    have hk (i : 𝒰.I₀) : 𝒰.f i ≫ k = s i :=
      𝒰.map_glueMorphismsOfLocallyDirected s hs i
    have hkh : k ≫ h = 𝟙 X := by
      apply 𝒰.hom_ext
      intro i
      rw [← Category.assoc, hk i, Category.comp_id]
      change ((e i).hom ≫ Spec.map (limit.π R (op i))) ≫ h = 𝒰.f i
      rw [Category.assoc, hh (op i)]
      change (e i).hom ≫ ((e i).inv ≫ 𝒰.f i) = 𝒰.f i
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hhk : h ≫ k = 𝟙 (Spec (limit R)) := by
      apply OMA.Mo297158.spec_limit_hom_ext R
      intro i
      rw [← Category.assoc, hh i, Category.comp_id]
      change ((e (unop i)).inv ≫ 𝒰.f (unop i)) ≫ k = Spec.map (limit.π R i)
      rw [Category.assoc, hk (unop i)]
      change (e (unop i)).inv ≫ ((e (unop i)).hom ≫ Spec.map (limit.π R i)) =
        Spec.map (limit.π R i)
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    let _ : IsIso k := ⟨⟨h, hkh, hhk⟩⟩
    exact IsAffine.of_isIso k
