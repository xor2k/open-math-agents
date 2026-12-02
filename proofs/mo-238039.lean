import OMAStatements.S_mo_238039

open Polynomial

private theorem prod_monomials {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (d : ι → ℕ) (a : ι → R) :
    (∏ i ∈ s, monomial (d i) (a i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero_one]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_238039.main := by
  intro n k
  dsimp only
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin (k + 1))
    (fun i j => monomial j.val
      (monomial ((i.val + 1) * j.val) ((i.val + 1).factorial ^ j.val)))]
  simp only [finsetSum_coeff, OMA.S_mo_238039.partitionWeight]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_monomials, prod_monomials]
  by_cases hk : (∑ i, (m i).val) = k <;> simp [coeff_monomial, hk]
