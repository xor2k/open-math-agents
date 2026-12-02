import OMAStatements.S_mo_388698
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_388698

namespace OMA.S_mo_388698_Proof

noncomputable def componentIsColimit {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G] :
    IsColimit (Cofan.mk (pullback π (structureMap S G)) (component π)) := by
  have hau : IsUniversalColimit (Sigma.cocone (Discrete.functor (fun _ : G => S))) :=
    FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct _)
  have hP : ∀ _ : G, IsPullback (𝟙 X) π π (𝟙 S) := fun _ =>
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hne : Nonempty (IsColimit (Cofan.mk (pullback π (structureMap S G)) (component π))) :=
    hau.nonempty_isColimit_of_isPullback_left (fun _ => 𝟙 S) (structureMap S G) π
      (fun _ => 𝟙 X) (fun _ => π) hP (IsPullback.of_hasPullback π (structureMap S G))
      (Cofan.mk (pullback π (structureMap S G)) (component π)) (Iso.refl _)
      (fun g => by dsimp [Cofan.inj]; exact Sigma.ι_desc _ g)
      (fun g => by dsimp [Cofan.inj, component]; exact pullback.lift_fst _ _ _)
      (fun g => by dsimp [Cofan.inj, component]; erw [Category.id_comp]; exact pullback.lift_snd _ _ _)
  exact Classical.choice hne

lemma component_desc {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G]
    {Y : Scheme.{u}} (f : G → (X ⟶ Y)) (g : G) :
    component π g ≫ Cofan.IsColimit.desc (componentIsColimit π G) f = f g :=
  (componentIsColimit π G).fac (Cofan.mk Y f) ⟨g⟩

end OMA.S_mo_388698_Proof

theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  let hc := OMA.S_mo_388698_Proof.componentIsColimit π G
  refine ⟨⟨?toFun, ?invFun, ?left_inv, ?right_inv⟩, ?comm⟩
  · intro ρ
    refine ⟨Cofan.IsColimit.desc hc (fun g => (ρ g).hom.left), ?_, ?_, ?_⟩
    · refine Cofan.IsColimit.hom_ext hc _ _ fun g => ?_
      change component π g ≫ Cofan.IsColimit.desc hc (fun g => (ρ g).hom.left) ≫ π =
        component π g ≫ pullback.fst _ _ ≫ π
      rw [← Category.assoc, OMA.S_mo_388698_Proof.component_desc]
      rw [← Category.assoc, component, pullback.lift_fst, Category.id_comp]
      exact Over.w (ρ g).hom
    · refine (OMA.S_mo_388698_Proof.component_desc π G (fun g => (ρ g).hom.left) 1).trans ?_
      simp only [map_one]
      rfl
    · intro g h
      rw [OMA.S_mo_388698_Proof.component_desc, OMA.S_mo_388698_Proof.component_desc,
        OMA.S_mo_388698_Proof.component_desc]
      simp [Aut.Aut_mul_def]
      rfl
  · intro a
    refine
      { toFun := fun g =>
          { hom := Over.homMk (component π g ≫ a.val) (by
              dsimp; rw [Category.assoc, a.2.1, ← Category.assoc, component, pullback.lift_fst, Category.id_comp])
            inv := Over.homMk (component π g⁻¹ ≫ a.val) (by
              dsimp; rw [Category.assoc, a.2.1, ← Category.assoc, component, pullback.lift_fst, Category.id_comp])
            hom_inv_id := by
              ext1
              dsimp
              simp only [Over.homMk_left]
              rw [← a.2.2.2 g⁻¹ g, inv_mul_cancel, a.2.2.1]
            inv_hom_id := by
              ext1
              dsimp
              simp only [Over.homMk_left]
              rw [← a.2.2.2 g g⁻¹, mul_inv_cancel, a.2.2.1] }
        map_one' := by
          ext1; ext1
          exact a.2.2.1
        map_mul' := fun g h => by
          ext1; ext1
          exact a.2.2.2 g h }
  · intro ρ
    ext g
    simp only [MonoidHom.coe_mk]
    exact OMA.S_mo_388698_Proof.component_desc π G (fun g => (ρ g).hom.left) g
  · intro a
    refine Subtype.ext ?_
    refine Cofan.IsColimit.hom_ext hc _ _ fun g => ?_
    exact OMA.S_mo_388698_Proof.component_desc π G (fun g => component π g ≫ a.val) g
  · intro ρ g
    exact OMA.S_mo_388698_Proof.component_desc π G (fun g => (ρ g).hom.left) g
