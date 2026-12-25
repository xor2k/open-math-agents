import OMAStatements.S_mo_239998
import Mathlib

open CategoryTheory LaurentPolynomial OMA.S_mo_239998

namespace OMA_Helpers

theorem part1a (G : Type) [Group G] (Y : Type) [Groupoid.{0} Y]
    (e : Maps Circle₁ Y ≌ Maps PUnit (SingleObj G)) : Subsingleton G := by
  have conn : ∀ A B : Maps PUnit (SingleObj G), Nonempty (A ≅ B) := by
    intro A B
    refine ⟨NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G)) ?_⟩
    intro X Z f
    have hf : f = 𝟙 X := rfl
    subst hf
    erw [A.map_id, B.map_id]
    rfl
  have conn' : ∀ A B : Maps Circle₁ Y, Nonempty (A ≅ B) := fun A B =>
    (conn (e.functor.obj A) (e.functor.obj B)).map e.functor.preimageIso
  have key : ∀ (K : Maps Circle₁ Y) (α : K ⟶ K), α = 𝟙 K := by
    intro K α
    ext x
    let y := K.obj x
    let a : Aut y := (Groupoid.isoEquivHom y y).symm (α.app x)
    let L : Maps Circle₁ Y := SingleObj.functor
      ((Units.coeHom (End y)).comp ((Aut.unitsEndEquivAut y).symm.toMonoidHom.comp (zpowersHom (Aut y) a)))
    let C : Maps Circle₁ Y := (Functor.const _).obj y
    obtain ⟨φ⟩ := conn' L C
    have h := φ.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℤ))
    have h0 : zpowersHom (Aut y) a (Multiplicative.ofAdd (1 : ℤ)) = a := by
      rw [zpowersHom_apply]; exact zpow_one a
    have h1 : L.map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℤ)) = α.app x := by
      change (((Aut.unitsEndEquivAut y).symm
        (zpowersHom (Aut y) a (Multiplicative.ofAdd (1 : ℤ)))) : End y) = _
      rw [h0]; rfl
    rw [h1] at h
    let p : y ⟶ y := φ.hom.app (SingleObj.star _)
    have h3 : (α.app x : y ⟶ y) ≫ p = p ≫ 𝟙 y := h
    rw [Category.comp_id] at h3
    exact (cancel_mono p).1 (h3.trans (Category.id_comp p).symm)
  let F : Maps PUnit (SingleObj G) := (Functor.const _).obj (SingleObj.star G)
  have tr : ∀ g : G, g = 1 := by
    intro g
    let η : F ⟶ F := (Functor.const _).map (X := SingleObj.star G) (Y := SingleObj.star G) g
    have h : η = 𝟙 F := e.inverse.map_injective (by rw [key _ (e.inverse.map η), key _ (e.inverse.map (𝟙 F))])
    exact congrArg (fun z : F ⟶ F => z.app (SingleObj.star _)) h
  exact ⟨fun a b => (tr a).trans (tr b).symm⟩

theorem part1b (G : Type) [Group G] [Subsingleton G] :
    Nonempty (Maps Circle₁ (SingleObj G) ≌ Maps PUnit (SingleObj G)) := by
  have s : ∀ (a b : SingleObj G) (f g : a ⟶ b), f = g := fun a b f g =>
    Subsingleton.elim (α := G) f g
  let P : Maps Circle₁ (SingleObj G) ⥤ Maps PUnit (SingleObj G) :=
    (Functor.const _).obj ((Functor.const _).obj (SingleObj.star G))
  let Q : Maps PUnit (SingleObj G) ⥤ Maps Circle₁ (SingleObj G) :=
    (Functor.const _).obj ((Functor.const _).obj (SingleObj.star G))
  refine ⟨CategoryTheory.Equivalence.mk P Q ?_ ?_⟩
  · exact NatIso.ofComponents (fun A => NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G))
      (fun _ => s _ _ _ _)) (fun _ => by ext; exact s _ _ _ _)
  · exact NatIso.ofComponents (fun A => NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G))
      (fun _ => s _ _ _ _)) (fun _ => by ext; exact s _ _ _ _)

theorem part2 (h d : ℕ) (y : ℤ[T;T⁻¹])
    (H : (1 + T 1) * surface h * y = surface h * (C (d : ℤ) * T (-1))) : d = 0 := by
  have hs : surface h ≠ 0 := by
    intro h0
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h0
    have h2 : (1 + 2 * (h : ℤ) + 1) = 0 := by
      simpa only [surface, map_add, map_mul, map_one, map_zero, eval₂_C, eval₂_T, one_zpow,
        Units.val_one, mul_one, RingHom.id_apply] using h1
    omega
  have H2 : (1 + T 1) * y = C (d : ℤ) * T (-1) := by
    apply mul_left_cancel₀ hs
    rw [← H]; ring
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)) H2
  simpa using this

theorem part3 (Γ G : Type) [Group Γ] [Group G] :
      (pullback Γ G).Full ∧ (pullback Γ G).Faithful ∧
      ∀ F, (pullback Γ G).essImage F ↔ ∀ t, circleHolonomy F t = 1 := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro A B f
    refine ⟨⟨fun x => f.app (SingleObj.star _), ?_⟩, ?_⟩
    · intro X Z g
      exact f.naturality (X := SingleObj.star _) (Y := SingleObj.star _) ((1, g) : Circle₁ × Γ)
    · ext x; rfl
  · intro A B f g h
    ext x
    exact congrArg (fun z => z.app (SingleObj.star _)) h
  · intro F
    constructor
    · rintro ⟨K, ⟨φ⟩⟩ t
      have h := φ.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
        ((t, 1) : Circle₁ × Γ)
      have h1 : ((pullback Γ G).obj K).map (X := SingleObj.star _) (Y := SingleObj.star _)
        ((t, 1) : Circle₁ × Γ) = 𝟙 _ := K.map_id (SingleObj.star Γ)
      rw [h1, Category.id_comp] at h
      have h2 : (φ.hom.app (SingleObj.star _) : G) = circleHolonomy F t * (φ.hom.app (SingleObj.star _) : G) := h
      exact (mul_eq_right.1 h2.symm)
    · intro H
      let K : Maps Γ (SingleObj G) :=
        SingleObj.mapHom _ _ (MonoidHom.inr Circle₁ Γ) ⋙ F
      refine ⟨K, ⟨NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G)) ?_⟩⟩
      rintro X Z ⟨t, g⟩
      have h1 : F.map (X := SingleObj.star _) (Y := SingleObj.star _) ((t, g) : Circle₁ × Γ)
          = F.map (X := SingleObj.star _) (Y := SingleObj.star _) ((1, g) : Circle₁ × Γ) := by
        have h2 := F.map_comp (X := SingleObj.star _) (Y := SingleObj.star _)
          (Z := SingleObj.star _) ((1, g) : Circle₁ × Γ) ((t, 1) : Circle₁ × Γ)
        have h4 : ((t, g) : Circle₁ × Γ) = (t, 1) * (1, g) := by simp
        rw [h4]
        refine h2.trans ?_
        have h5 := H t
        change (circleHolonomy F t : G) * _ = _
        rw [h5]; exact one_mul (M := G) _
      change (1 : G) * (F.map (X := SingleObj.star _) (Y := SingleObj.star _) ((1, g) : Circle₁ × Γ) : G)
        = (F.map (X := SingleObj.star _) (Y := SingleObj.star _) ((t, g) : Circle₁ × Γ) : G) * (1 : G)
      rw [h1]; exact (one_mul (M := G) _).trans (mul_one (M := G) _).symm

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_239998.main := by
  refine ⟨fun G _ => ⟨?_, ?_⟩, fun h d => ⟨?_, ?_⟩, fun Γ G _ _ => OMA_Helpers.part3 Γ G⟩
  · rintro ⟨Y, _, ⟨e⟩⟩
    exact OMA_Helpers.part1a G Y e
  · intro _
    exact ⟨SingleObj G, inferInstance, OMA_Helpers.part1b G⟩
  · rintro ⟨y, H⟩
    exact OMA_Helpers.part2 h d y H
  · rintro rfl
    exact ⟨0, by simp⟩
