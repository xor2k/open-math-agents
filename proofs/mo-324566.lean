import OMAStatements.S_mo_324566
import Mathlib

open OMA.S_mo_324566

theorem OMA.solution : type_of% @OMA.S_mo_324566.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Euler characteristics of C, M = dC, and glued 4-manifold
    refine ⟨by decide, fun b h03 h12 => by unfold chi3; linarith, fun χX χC χM hC hM => by linarith⟩
  · -- (2) Involution property of Stein cork twist
    intro B t hinv
    refine ⟨?_, fun b => hinv b⟩
    ext b
    exact t.symm_apply_eq.mpr (hinv b).symm
  · -- (3) Extending t to T : C ~= C induces a bijection between glued spaces fixing X
    intro X C B i j t T hext
    have hTsymm : ∀ b : B, T.symm (j (t b)) = j b := fun b =>
      T.symm_apply_eq.mpr (hext b).symm
    let fwd : X ⊕ C → Quotient (glueRel i j t) := fun p =>
      Quotient.mk (glueRel i j t) (Sum.map id T p)
    let bwd : X ⊕ C → Quotient (glueRel i j (Equiv.refl B)) := fun p =>
      Quotient.mk (glueRel i j (Equiv.refl B)) (Sum.map id T.symm p)
    have hfwd_resp : ∀ p q : X ⊕ C, (glueRel i j (Equiv.refl B)).r p q → fwd p = fwd q := by
      intro p q hrel
      induction hrel with
      | rel a b hab =>
        obtain ⟨x, rfl, rfl⟩ := hab
        refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨x, rfl, ?_⟩)
        simp [hext x]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hbwd_resp : ∀ p q : X ⊕ C, (glueRel i j t).r p q → bwd p = bwd q := by
      intro p q hrel
      induction hrel with
      | rel a b hab =>
        obtain ⟨x, rfl, rfl⟩ := hab
        refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨x, rfl, ?_⟩)
        simp [hTsymm x]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨{
      toFun := Quotient.lift fwd hfwd_resp
      invFun := Quotient.lift bwd hbwd_resp
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | _ p
        cases p with
        | inl x => rfl
        | inr c => change Quotient.mk _ (Sum.inr (T.symm (T c))) = _; simp
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | _ p
        cases p with
        | inl x => rfl
        | inr c => change Quotient.mk _ (Sum.inr (T (T.symm c))) = _; simp
    }, fun x => rfl⟩
