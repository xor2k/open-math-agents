import OMAStatements.S_mo_343408
import Mathlib.CategoryTheory.Limits.Connected

open CategoryTheory Limits

namespace ConstantDiagram

variable {C D : Type} [SmallCategory C] [SmallCategory D] {S : D}

private lemma legs_eq (s : Cocone ((Functor.const C).obj S)) {i j : C}
    (h : Zigzag i j) : s.ι.app i = s.ι.app j := by
  have step {a b : C} (f : a ⟶ b) : s.ι.app a = s.ι.app b := by
    simpa using (s.w f).symm
  change Relation.ReflTransGen Zag i j at h
  induction h with
  | refl => rfl
  | tail _ e ih =>
    apply ih.trans
    rcases e with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact step f
    · exact (step f).symm

private def legs (s : Cocone ((Functor.const C).obj S)) :
    ConnectedComponents C → (S ⟶ s.pt) :=
  Quotient.lift (s := Zigzag.setoid C) (fun j => s.ι.app j)
    (fun _ _ h => legs_eq s h)

end ConstantDiagram

open ConstantDiagram

theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  have hc : IsColimit (OMA.S_mo_343408.constCocone C S) := by
    refine { desc := fun s => Sigma.desc (f := fun _ : ConnectedComponents C => S) (legs s)
             fac := ?_
             uniq := ?_ }
    · intro s j
      exact Sigma.ι_desc (f := fun _ : ConnectedComponents C => S) (legs s)
        (ConnectedComponents.mk j)
    · intro s m hm
      apply Sigma.hom_ext
      intro c
      rw [Sigma.ι_desc]
      induction c using Quotient.inductionOn with
      | _ j => exact hm j
  refine ⟨⟨hc⟩, fun h => ?_⟩
  exact ⟨hc.coconePointUniqueUpToIso (isColimitConstCocone C S)⟩
