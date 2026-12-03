import OMAStatements.S_mo_78906

open MvPolynomial

namespace OMA.S_mo_78906_proof

open OMA.S_mo_78906

private lemma blockDegree_apply_none {n : ℕ} (B : Finset (Fin n)) :
    blockDegree B none = 1 := by
  simp [blockDegree]

private lemma blockDegree_apply_some {n : ℕ} (B : Finset (Fin n)) (i : Fin n) :
    blockDegree B (some i) = if i ∈ B then 1 else 0 := by
  simp [blockDegree, Finsupp.single_apply, Finset.sum_ite_eq']

private lemma targetDegree_apply_none (a n : ℕ) :
    targetDegree a n none = a := by
  simp [targetDegree]

private lemma targetDegree_apply_some (a n : ℕ) (i : Fin n) :
    targetDegree a n (some i) = 1 := by
  simp [targetDegree, Finsupp.single_apply, Finset.sum_ite_eq']

private lemma sum_blockDegree_eq_targetDegree_iff {a n : ℕ} (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔
      P.card = a ∧ ∀ i : Fin n, (P.filter (fun B => i ∈ B)).card = 1 := by
  rw [Finsupp.ext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h none
      simpa [Finsupp.coe_finsetSum, blockDegree_apply_none, targetDegree_apply_none] using h0
    · intro i
      have hi := h (some i)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, blockDegree_apply_some,
        targetDegree_apply_some] at hi
      rwa [Finset.card_filter]
  · rintro ⟨hcard, hcov⟩ x
    cases x with
    | none =>
      simpa [Finsupp.coe_finsetSum, blockDegree_apply_none, targetDegree_apply_none] using hcard
    | some i =>
      have hi := hcov i
      rw [Finset.card_filter] at hi
      simpa [Finsupp.coe_finsetSum, blockDegree_apply_some, targetDegree_apply_some] using hi

private lemma prod_monomial_blockDegree {n : ℕ} (P : Finset (Finset (Fin n))) :
    ∏ B ∈ P, monomial (blockDegree B) (1 : ℕ) = monomial (∑ B ∈ P, blockDegree B) 1 := by
  induction P using Finset.induction with
  | empty => simp
  | @insert B P hB ih =>
    rw [Finset.prod_insert hB, Finset.sum_insert hB, ih, monomial_mul, one_mul]

private lemma generatingPolynomial_eq_sum (b n : ℕ) :
    generatingPolynomial b n =
      ∑ P ∈ (admissibleBlocks b n).powerset, monomial (∑ B ∈ P, blockDegree B) (1 : ℕ) := by
  unfold generatingPolynomial
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun P _ => prod_monomial_blockDegree P

end OMA.S_mo_78906_proof

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  rw [OMA.S_mo_78906_proof.generatingPolynomial_eq_sum, coeff_sum]
  simp only [coeff_monomial, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext P
  simp only [Finset.mem_filter, OMA.S_mo_78906.partitions, and_congr_right_iff]
  intro _
  exact OMA.S_mo_78906_proof.sum_blockDegree_eq_targetDegree_iff P
