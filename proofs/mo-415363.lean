import OMAStatements.S_mo_415363

open OMA.S_mo_415363
open CategoryTheory

universe u

namespace OMA415363

def homOfFn {A B : (Type u)ᵒᵖ} (f : B.unop → A.unop) : A ⟶ B :=
  Quiver.Hom.op (↾f)

lemma op_hom_ext {A B : (Type u)ᵒᵖ} {f g : A ⟶ B}
    (h : ∀ x, f.unop x = g.unop x) : f = g := by
  apply Quiver.Hom.unop_inj
  ext x
  exact h x

def pointEquiv (A : (Type u)ᵒᵖ) : (A ⟶ Opposite.op (PUnit : Type u)) ≃ A.unop where
  toFun a := a.unop PUnit.unit
  invFun x := homOfFn (fun _ => x)
  left_inv a := by
    apply op_hom_ext
    intro p
    cases p
    rfl
  right_inv x := rfl

lemma pointEquiv_comp {A B : (Type u)ᵒᵖ} (f : A ⟶ B)
    (a : B ⟶ Opposite.op (PUnit : Type u)) :
    pointEquiv A (f ≫ a) = f.unop (pointEquiv B a) := rfl

end OMA415363

open OMA415363

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  constructor
  · intro C inst X h
    classical
    let T := Σ Y : C, Y ⟶ X
    obtain ⟨Y, f, i, hi, hcart⟩ := h X (T → Prop) (fun _ => 𝟙 X)
    let j : (T → Prop) → T := fun s => ⟨Y, i.symm s⟩
    have hj : Function.Injective j := by
      intro s t e
      apply i.symm.injective
      exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
    let d : T → Prop := fun x => ∃ s : T → Prop, j s = x ∧ ¬ s x
    by_cases hd : d (j d)
    · have hd' := hd
      obtain ⟨s, hs, hnot⟩ := hd'
      have e : s = d := hj hs
      subst s
      exact hnot hd
    · exact hd ⟨d, rfl, hd⟩
  · intro A Y' f'
    let Y := Opposite.op Y'
    let f : A ⟶ Y := homOfFn fun y => pointEquiv A (f' y)
    let i : (Y ⟶ Opposite.op (PUnit : Type _)) ≃ Y' := pointEquiv Y
    refine ⟨Y, f, i, ?_, ?_⟩
    · intro a
      apply (pointEquiv A).injective
      rw [pointEquiv_comp]
      rfl
    · intro Z g v' h
      let v : Y ⟶ Z := homOfFn fun z => i (v' ((pointEquiv Z).symm z))
      have hv (a : Z ⟶ Opposite.op (PUnit : Type _)) : v' a = v ≫ a := by
        apply i.injective
        change i (v' a) = pointEquiv Y (v ≫ a)
        rw [pointEquiv_comp]
        change i (v' a) = i (v' ((pointEquiv Z).symm (pointEquiv Z a)))
        rw [Equiv.symm_apply_apply]
      refine ⟨v, ⟨?_, hv⟩, ?_⟩
      · apply op_hom_ext
        intro z
        let a := (pointEquiv Z).symm z
        have e : f ≫ (v ≫ a) = g ≫ a := by
          rw [← hv a]
          exact h a
        have he := congrArg (pointEquiv A) e
        change f.unop (v.unop z) = g.unop z
        simpa only [pointEquiv_comp, Equiv.apply_symm_apply, a] using he
      · intro w hw
        apply op_hom_ext
        intro z
        let a := (pointEquiv Z).symm z
        have he := congrArg i ((hw.2 a).symm.trans (hv a))
        change pointEquiv Y (w ≫ a) = pointEquiv Y (v ≫ a) at he
        simpa only [pointEquiv_comp, Equiv.apply_symm_apply, a] using he
