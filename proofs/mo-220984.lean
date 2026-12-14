import OMAStatements.S_mo_220984

open CategoryTheory OMA.S_mo_220984

namespace SkeletonHelper

noncomputable def toClasses {C : Type} [Category C] {S : Set C}
    (h : IsSkeletonSet S) : S ≃ Quotient (isoSetoid C) :=
  Equiv.ofBijective (fun x : S => Quotient.mk (isoSetoid C) x.val) (by
    constructor
    · intro x y he
      exact Subtype.ext (h.1 x.val x.property y.val y.property (Quotient.exact he))
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        obtain ⟨y, hy, hxy⟩ := h.2 x
        exact ⟨⟨y, hy⟩, (Quotient.sound hxy).symm⟩)

end SkeletonHelper

open SkeletonHelper

theorem OMA.solution : type_of% @OMA.S_mo_220984.main := by
  intro C inst
  constructor
  · constructor
    · rintro ⟨S, h⟩
      exact ⟨fun q => ((toClasses h).symm q).val, (toClasses h).apply_symm_apply⟩
    · rintro ⟨s, hs⟩
      refine ⟨Set.range s, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hi
        have he : Quotient.mk (isoSetoid C) (s p) = Quotient.mk (isoSetoid C) (s q) :=
          Quotient.sound hi
        rw [hs, hs] at he
        exact congrArg s he
      · intro x
        let q := Quotient.mk (isoSetoid C) x
        exact ⟨s q, ⟨q, rfl⟩, Quotient.exact (hs q).symm⟩
  · intro S₁ S₂ h₁ h₂
    refine ⟨(toClasses h₁).trans (toClasses h₂).symm, ?_⟩
    intro x
    exact Quotient.exact ((toClasses h₂).apply_symm_apply (toClasses h₁ x)).symm
