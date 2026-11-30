import OMAStatements.S_mo_99908
import Mathlib

namespace OMA.P_mo_99908

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (τ : A ⥤ B) [PreservesFiniteLimits τ]

/-- The right component of a monomorphism of the glued category is a monomorphism
(the projection to `A` has the left adjoint `W ↦ (0, W, 0)`). -/
lemma mono_right {P Q : Comma (𝟭 B) τ} (f : P ⟶ Q) [Mono f] : Mono f.right := by
  refine ⟨fun {W} a b hab => ?_⟩
  let W' : Comma (𝟭 B) τ := { left := 0, right := W, hom := 0 }
  let a' : W' ⟶ P := { left := 0, right := a, w := by simp [W'] }
  let b' : W' ⟶ P := { left := 0, right := b, w := by simp [W'] }
  have h : a' ≫ f = b' ≫ f := by
    refine CommaMorphism.ext ?_ ?_
    · simp [a', b']
    · simpa [a', b'] using hab
  have h2 : a' = b' := (cancel_mono f).1 h
  have h3 := congrArg CommaMorphism.right h2
  simpa [a', b'] using h3

/-- The left component of a monomorphism of the glued category is a monomorphism
(here left exactness of `τ` is used). -/
lemma mono_left {P Q : Comma (𝟭 B) τ} (f : P ⟶ Q) [Mono f] : Mono f.left := by
  haveI : Mono f.right := mono_right τ f
  haveI : Mono (τ.map f.right) := inferInstance
  refine Preadditive.mono_of_cancel_zero _ (fun {W} a ha => ?_)
  have hw : f.left ≫ Q.hom = P.hom ≫ τ.map f.right := by
    simpa using f.w
  have ha2 : a ≫ P.hom = 0 := by
    have : (a ≫ P.hom) ≫ τ.map f.right = 0 ≫ τ.map f.right := by
      rw [Category.assoc, ← hw, ← Category.assoc, ha]; simp
    exact (cancel_mono (τ.map f.right)).1 this
  let W' : Comma (𝟭 B) τ := { left := W, right := 0, hom := 0 }
  let a' : W' ⟶ P := { left := a, right := 0, w := by simp [W', ha2] }
  let b' : W' ⟶ P := { left := 0, right := 0, w := by simp [W'] }
  have h : a' ≫ f = b' ≫ f := by
    refine CommaMorphism.ext ?_ ?_
    · simpa [a', b'] using ha
    · simp [a', b']
  have h2 : a' = b' := (cancel_mono f).1 h
  have h3 := congrArg CommaMorphism.left h2
  simpa [a', b'] using h3

/-- The object `(τ I ⨯ J, I, fst)`. -/
noncomputable abbrev glue (I : A) (J : B) : Comma (𝟭 B) τ :=
  { left := τ.obj I ⨯ J, right := I, hom := prod.fst }

lemma glue_injective (I : A) (J : B) [Injective I] [Injective J] :
    Injective (glue τ I J) := by
  refine ⟨fun {P Q} g f _ => ?_⟩
  haveI : Injective (glue τ I J).right := ‹Injective I›
  haveI : Mono f.right := mono_right τ f
  haveI : Mono f.left := mono_left τ f
  have hfw : f.left ≫ Q.hom = P.hom ≫ τ.map f.right := by
    simpa using f.w
  have hgw : g.left ≫ (prod.fst : τ.obj I ⨯ J ⟶ τ.obj I) = P.hom ≫ τ.map g.right := by
    simpa [glue] using g.w
  let r : Q.right ⟶ I := Injective.factorThru g.right f.right
  have hr : f.right ≫ r = g.right := Injective.comp_factorThru g.right f.right
  let l : Q.left ⟶ J :=
    Injective.factorThru (g.left ≫ (prod.snd : τ.obj I ⨯ J ⟶ J)) f.left
  have hl : f.left ≫ l = g.left ≫ (prod.snd : τ.obj I ⨯ J ⟶ J) :=
    Injective.comp_factorThru _ f.left
  let h : Q ⟶ glue τ I J :=
    { left := prod.lift (Q.hom ≫ τ.map r) l
      right := r
      w := by exact prod.lift_fst (Q.hom ≫ τ.map r) l }
  refine ⟨h, ?_⟩
  refine CommaMorphism.ext ?_ ?_
  · show f.left ≫ prod.lift (Q.hom ≫ τ.map r) l = g.left
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, hfw, Category.assoc,
        ← τ.map_comp, hr]
      exact hgw.symm
    · rw [Category.assoc, prod.lift_snd]
      exact hl
  · exact hr

lemma enough [EnoughInjectives A] [EnoughInjectives B] :
    EnoughInjectives (Comma (𝟭 B) τ) := by
  refine ⟨fun X => ?_⟩
  let I := Injective.under X.right
  let J := Injective.under X.left
  let i : X.right ⟶ I := Injective.ι X.right
  let j : X.left ⟶ J := Injective.ι X.left
  let e : X ⟶ glue τ I J :=
    { left := prod.lift (X.hom ≫ τ.map i) j
      right := i
      w := by exact prod.lift_fst (X.hom ≫ τ.map i) j }
  haveI : Injective (glue τ I J) := glue_injective τ I J
  have hm : Mono e := by
    refine ⟨fun {W} a b hab => ?_⟩
    have h1 := congrArg CommaMorphism.right hab
    have h2 := congrArg CommaMorphism.left hab
    have h1' : a.right ≫ i = b.right ≫ i := h1
    have h2' : a.left ≫ prod.lift (X.hom ≫ τ.map i) j
        = b.left ≫ prod.lift (X.hom ≫ τ.map i) j := h2
    have h3 : a.left ≫ j = b.left ≫ j := by
      have e1 : ∀ c : W.left ⟶ X.left,
          (c ≫ prod.lift (X.hom ≫ τ.map i) j) ≫ prod.snd = c ≫ j := fun c => by
        rw [Category.assoc, prod.lift_snd]
      rw [← e1, ← e1, h2']
    refine CommaMorphism.ext ?_ ?_
    · exact (cancel_mono j).1 h3
    · exact (cancel_mono i).1 h1'
  exact ⟨{ J := glue τ I J, injective := inferInstance, f := e, mono := hm }⟩

end OMA.P_mo_99908

theorem OMA.solution : type_of% @OMA.S_mo_99908.main := by
  intro A _ _ B _ _ τ _ _ _
  exact OMA.P_mo_99908.enough τ
