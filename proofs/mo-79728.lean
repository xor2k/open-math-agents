import OMAStatements.S_mo_79728
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic

open scoped BigOperators

namespace OMA.S_mo_79728.Helpers

private lemma eulerPoly_eq_prod {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    eulerPoly n x = ∏ i, x i := by
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih => rw [eulerPoly, Fin.prod_univ_succ, ih]

private lemma eulerPoly_mul {R : Type} [CommRing R] (n : ℕ) (ε x : Fin n → R) :
    eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x := by
  simp only [eulerPoly_eq_prod, Finset.prod_mul_distrib]

private lemma eulerPoly_swap {R : Type} [CommRing R] (n : ℕ) (a b : Fin n)
    (x : Fin n → R) : eulerPoly n (swapFin a b x) = eulerPoly n x := by
  simp only [eulerPoly_eq_prod]
  refine Fintype.prod_equiv (Equiv.swap a b) _ _ ?_
  intro i
  simp only [swapFin, Equiv.swap_apply_def]
  split_ifs <;> rfl

private lemma eulerPoly_one {R : Type} [CommRing R] (n : ℕ) :
    eulerPoly n (fun _ : Fin n => (1 : R)) = 1 := by
  simp [eulerPoly_eq_prod]

private lemma topPontryagin_eq_sq {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    topPontryagin n x = (eulerPoly n x) ^ 2 := by
  simp only [topPontryagin, pow_two, eulerPoly_mul]

end OMA.S_mo_79728.Helpers

open OMA.S_mo_79728 OMA.S_mo_79728.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨?_, ?_⟩
    · intro h2 e he
      have hmul : (2 : F) * e = 0 := by
        rw [two_mul]
        calc
          e + e = e + -e := congrArg (fun z => e + z) he.symm
          _ = 0 := add_neg_cancel e
      exact (mul_eq_zero.mp hmul).resolve_left h2
    · intro h2
      have h11 : (1 : F) + 1 = 0 := by
        rw [one_add_one_eq_two, h2]
      exact ⟨1, one_ne_zero, (eq_neg_of_add_eq_zero_left h11).symm⟩
  · exact @eulerPoly_mul
  · intro R _ n ε x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [eulerPoly_mul, h, one_mul]
    · rw [eulerPoly_mul, h, neg_one_mul]
  · exact @eulerPoly_swap
  · exact @topPontryagin_eq_sq
  · intro R _ n ε x hε
    unfold topPontryagin
    have hfun : (fun i => (ε i * x i) ^ 2) = (fun i => x i ^ 2) := by
      funext i
      rcases hε i with h | h <;> simp [h]
    rw [hfun]
  · intro F _ h2 n hn
    cases n with
    | zero => exact absurd hn (by decide)
    | succ m =>
      let y : Fin (m + 1) → F := fun i => if i = 0 then -1 else 1
      have hx : eulerPoly (m + 1) (fun _ => (1 : F)) = 1 := eulerPoly_one _
      have hy : eulerPoly (m + 1) y = -1 := by
        simp [y, eulerPoly, Fin.succ_ne_zero, eulerPoly_one]
      refine ⟨fun _ => 1, y, ?_, ?_, ?_⟩
      · rw [topPontryagin_eq_sq, topPontryagin_eq_sq, hx, hy]
        simp
      · rw [hx, hy]
      · rw [hx, hy]
        intro h
        apply h2
        calc
          (2 : F) = 1 + 1 := one_add_one_eq_two.symm
          _ = 1 + -1 := congrArg (fun z : F => 1 + z) h
          _ = 0 := add_neg_cancel 1
  · intro H_M H_N gStar target e₁ e₂ hg h1 h2
    exact hg (h1.trans h2.symm)
  · intro H_M H_N _ _ gStar hadd ⟨k, hk0, hgk⟩ e
    refine ⟨e + k, ?_, ?_⟩
    · intro h
      exact hk0 (add_left_cancel (h.trans (add_zero e).symm))
    · rw [hadd, hgk, add_zero]
