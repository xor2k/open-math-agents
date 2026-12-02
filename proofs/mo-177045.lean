import OMAStatements.S_mo_177045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  classical
  intro m n k l _ M
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro R C I hdet
    by_cases hI : Function.Surjective I
    · let e := Equiv.ofBijective I ⟨I.injective, hI⟩
      refine ⟨I, ?_⟩
      change ((M.submatrix R C).submatrix e e).det ≠ 0
      rwa [Matrix.det_submatrix_equiv_self]
    · obtain ⟨j, hj⟩ : ∃ j, ∀ a, I a ≠ j := by
        simpa [Function.Surjective] using hI
      cases l with
      | zero => exact Fin.elim0 j
      | succ l =>
        have hpre (a : Fin k) : ∃ b, j.succAbove b = I a :=
          Fin.exists_succAbove_eq (hj a)
        choose f hf using hpre
        let I' : Fin k ↪ Fin l := ⟨f, fun a b hab =>
          I.injective ((hf a).symm.trans ((congrArg j.succAbove hab).trans (hf b)))⟩
        have hfactor : j.succAbove ∘ I' = I := funext hf
        obtain ⟨i, hi⟩ : ∃ i : Fin (l + 1),
            ((M.submatrix R C).submatrix i.succAbove j.succAbove).det ≠ 0 := by
          by_contra! h
          rw [Matrix.det_succ_column _ j] at hdet
          exact hdet (Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero])
        obtain ⟨J, hJ⟩ := ih l (Nat.lt_succ_self l) (i.succAboveEmb.trans R)
          (j.succAboveEmb.trans C) I' hi
        refine ⟨J.trans i.succAboveEmb, ?_⟩
        change (M.submatrix (R ∘ i.succAbove ∘ J) (C ∘ I)).det ≠ 0
        rw [← hfactor]
        exact hJ
