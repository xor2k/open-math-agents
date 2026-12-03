import OMAStatements.S_mo_251068
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_251068

lemma degree_zero : degree 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

lemma degree_add (a b c d : ℕ) : degree a b + degree c d = degree (a + c) (b + d) := by
  ext i
  fin_cases i <;> rfl

lemma degree_inj {a b c d : ℕ} : degree a b = degree c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congr_fun (congr_arg DFunLike.coe h) 0
    have h1 := congr_fun (congr_arg DFunLike.coe h) 1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma sum_degree {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) :
    ∑ i ∈ s, degree (f i) (g i) = degree (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simp [degree_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, degree_add]

lemma prod_monomial {σ R ι : Type*} [DecidableEq ι] [CommSemiring R] (s : Finset ι)
    (d : ι → (σ →₀ ℕ)) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (d i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul]

end OMA.S_mo_251068

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  intro n d
  unfold OMA.S_mo_251068.factor
  rw [Fintype.prod_sum]
  simp_rw [OMA.S_mo_251068.prod_monomial, OMA.S_mo_251068.sum_degree]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, OMA.S_mo_251068.degree_inj]
  rw [← Finset.sum_filter]
