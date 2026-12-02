import OMAStatements.S_mo_351785
import Mathlib

namespace H351785
open OMA.S_mo_351785
lemma sign_mul' {n : ℕ} (a b : Equiv.Perm (Fin n)) : sign (a * b) = sign a * sign b := by
  simp [sign, Equiv.Perm.sign_mul]
lemma sign_sq {n : ℕ} (a : Equiv.Perm (Fin n)) : sign a * sign a = 1 := by
  rw [← sign_mul']; unfold sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [h]
end H351785
theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  open OMA.S_mo_351785 H351785 in
  refine ⟨?_, ?_⟩
  · intro n r T τ
    unfold cayley
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.piCongrRight fun j => Equiv.mulLeft (τ j)) _ _ ?_
    intro σ
    simp only [Equiv.piCongrRight_apply, Equiv.coe_mulLeft, Pi.map_apply, Equiv.Perm.mul_apply]
    have key : ∏ x, sign (τ x) * sign (τ x * σ x) = ∏ x, sign (σ x) :=
      Finset.prod_congr rfl fun x _ => by rw [sign_mul', ← mul_assoc, sign_sq, one_mul]
    rw [← mul_assoc, ← Finset.prod_mul_distrib, key]
  · intro n r T hn hr
    unfold cayley
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    set c := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    have hc : sign c = -1 := by simp [c, sign, Equiv.Perm.sign_swap h01]
    set S := ∑ σ : Fin r → Equiv.Perm (Fin n), (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)
    have : S = -S := by
      have e := (Equiv.sum_comp (Equiv.piCongrRight fun _ => Equiv.mulRight c)
        (fun σ : Fin r → Equiv.Perm (Fin n) => (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)))
      show _ = -(∑ σ : Fin r → Equiv.Perm (Fin n), _)
      rw [← e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Equiv.piCongrRight_apply, Equiv.coe_mulRight, Pi.map_apply, Equiv.Perm.mul_apply,
        sign_mul', hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hr.neg_one_pow]
      rw [Equiv.prod_comp c (fun i => T (fun j => σ j i))]
      ring
    have : S = 0 := by linarith
    rw [this, zero_div]
