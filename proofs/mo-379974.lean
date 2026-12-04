import OMAStatements.S_mo_379974

open OMA.S_mo_379974
open CategoryTheory MonoidalCategory

namespace OMAMo379974

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

lemma class_eq_iff (A B : C) : cls A = cls B ↔ Nonempty (A ≅ B) :=
  ⟨@Quotient.exact C (isIsomorphicSetoid C) A B,
    @Quotient.sound C (isIsomorphicSetoid C) A B⟩

def classMul (a b : Classes C) : Classes C :=
  Quotient.liftOn₂ a b (fun A B => cls (A ⊗ B)) (by
    intro A B A' B' hA hB
    change Nonempty (A ≅ A') at hA
    change Nonempty (B ≅ B') at hB
    rcases hA with ⟨f⟩
    rcases hB with ⟨g⟩
    exact (class_eq_iff (A ⊗ B) (A' ⊗ B')).2 ⟨tensorIso f g⟩)

def classMonoid : Monoid (Classes C) where
  one := cls (𝟙_ C)
  mul := classMul (C := C)
  one_mul := by
    intro a
    refine Quotient.inductionOn a ?_
    intro A
    change cls ((𝟙_ C) ⊗ A) = cls A
    exact (class_eq_iff _ _).2 ⟨MonoidalCategory.leftUnitor A⟩
  mul_one := by
    intro a
    refine Quotient.inductionOn a ?_
    intro A
    change cls (A ⊗ (𝟙_ C)) = cls A
    exact (class_eq_iff _ _).2 ⟨MonoidalCategory.rightUnitor A⟩
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro A B D
    change cls ((A ⊗ B) ⊗ D) = cls (A ⊗ (B ⊗ D))
    exact (class_eq_iff _ _).2 ⟨MonoidalCategory.associator A B D⟩

end OMAMo379974

open OMAMo379974

theorem OMA.solution : type_of% @OMA.S_mo_379974.main := by
  intro C _ _
  letI m : Monoid (Classes C) := classMonoid (C := C)
  refine ⟨m, rfl, fun A B => rfl, ?_⟩
  have hunit (X : C) : TensorUnitLike X ↔ IsUnit (cls X) := by
    rw [isUnit_iff_exists]
    constructor
    · rintro ⟨Y, hXY, hYX⟩
      refine ⟨cls Y, ?_⟩
      change cls (X ⊗ Y) = cls (𝟙_ C) ∧ cls (Y ⊗ X) = cls (𝟙_ C)
      exact ⟨(class_eq_iff _ _).2 hXY, (class_eq_iff _ _).2 hYX⟩
    · rintro ⟨y, hy⟩
      rcases Quotient.exists_rep y with ⟨Y, rfl⟩
      change cls (X ⊗ Y) = cls (𝟙_ C) ∧ cls (Y ⊗ X) = cls (𝟙_ C) at hy
      exact ⟨Y, (class_eq_iff _ _).1 hy.1, (class_eq_iff _ _).1 hy.2⟩
  intro X
  constructor
  · rintro ⟨hNonunit, hFactor⟩
    refine ⟨fun h => hNonunit ((hunit X).2 h), ?_⟩
    intro a b hab
    rcases Quotient.exists_rep a with ⟨A, rfl⟩
    rcases Quotient.exists_rep b with ⟨B, rfl⟩
    change cls X = cls (A ⊗ B) at hab
    exact (hFactor A B ((class_eq_iff _ _).1 hab)).imp (hunit A).1 (hunit B).1
  · rintro ⟨hNonunit, hFactor⟩
    refine ⟨fun h => hNonunit ((hunit X).1 h), ?_⟩
    intro A B hab
    have he : cls X = cls A * cls B := (class_eq_iff X (A ⊗ B)).2 hab
    exact (@hFactor (cls A) (cls B) he).imp (hunit A).2 (hunit B).2
