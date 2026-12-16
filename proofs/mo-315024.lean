import OMAStatements.S_mo_315024

namespace OMA.S_mo_315024.Helper

private lemma block_mul {R : Type} [Ring R] (A B : FormMatrix) (a b : R) :
    block A a * block B b = block (A * B) (a * b) := by
  ext r t
  simp only [Matrix.mul_apply, block, smul_mul_smul_comm, ← Finset.sum_smul]

private lemma block_add_right {R : Type} [Ring R] (A : FormMatrix) (a b : R) :
    block A (a + b) = block A a + block A b := by
  ext r s
  simp only [block, Matrix.add_apply, smul_add]

private lemma block_add_left {R : Type} [Ring R] (A B : FormMatrix) (a : R) :
    block (A + B) a = block A a + block B a := by
  ext r s
  simp only [block, Matrix.add_apply, add_smul]

private lemma block_sub_right {R : Type} [Ring R] (A : FormMatrix) (a b : R) :
    block A (a - b) = block A a - block A b := by
  ext r s
  simp only [block, Matrix.sub_apply, smul_sub]

private lemma block_neg_left {R : Type} [Ring R] (A : FormMatrix) (a : R) :
    block (-A) a = -block A a := by
  ext r s
  simp only [block, Matrix.neg_apply, neg_smul]

private lemma block_zero_left {R : Type} [Ring R] (a : R) :
    block 0 a = 0 := by
  ext r s
  simp only [block, Matrix.zero_apply, zero_smul]

private def formWeightedTrace (w : Fin 8 → ℤ) (A : FormMatrix) : ℤ :=
  ∑ s, w s * A s s

private lemma weightedTrace_block {K : Type} [CommRing K] {n : ℕ}
    (w : Fin 8 → ℤ) (A : FormMatrix) (c : Matrix (Fin n) (Fin n) K) :
    weightedTrace w (block A c) = formWeightedTrace w A • Matrix.trace c := by
  simp only [weightedTrace, formWeightedTrace, block, Matrix.trace_smul, smul_smul,
    Finset.sum_smul]

private lemma part1 :
    ∀ i, hodge * wedge i * hodge = parity * contract i ∧
      hodge * contract i * hodge = wedge i * parity ∧
      ∀ r s, (hodge * wedge i * hodge) r s =
        (-1 : ℤ) ^ (degree s - 1) * contract i r s := by
  decide

private lemma hodge_middle_hodge : hodge * middleSign * hodge = middleSign := by
  decide

private lemma part3_m1 :
    (∀ i : Fin 3, wedge i * middleSign * wedge i * middleSign = 0) ∧
    (wedge 0 * middleSign * wedge 1 * middleSign = -(wedge 0 * wedge 1 * parity)) ∧
    (wedge 1 * middleSign * wedge 0 * middleSign = wedge 0 * wedge 1 * parity) ∧
    (wedge 0 * middleSign * wedge 2 * middleSign = -(wedge 0 * wedge 2 * parity)) ∧
    (wedge 2 * middleSign * wedge 0 * middleSign = wedge 0 * wedge 2 * parity) ∧
    (wedge 1 * middleSign * wedge 2 * middleSign = -(wedge 1 * wedge 2 * parity)) ∧
    (wedge 2 * middleSign * wedge 1 * middleSign = wedge 1 * wedge 2 * parity) := by
  decide

private lemma part3_m2 :
    (∀ i : Fin 3, hodge * wedge i * middleSign * wedge i * hodge * middleSign = 0) ∧
    (hodge * wedge 0 * middleSign * wedge 1 * hodge * middleSign = -(contract 0 * contract 1 * parity)) ∧
    (hodge * wedge 1 * middleSign * wedge 0 * hodge * middleSign = contract 0 * contract 1 * parity) ∧
    (hodge * wedge 0 * middleSign * wedge 2 * hodge * middleSign = -(contract 0 * contract 2 * parity)) ∧
    (hodge * wedge 2 * middleSign * wedge 0 * hodge * middleSign = contract 0 * contract 2 * parity) ∧
    (hodge * wedge 1 * middleSign * wedge 2 * hodge * middleSign = -(contract 1 * contract 2 * parity)) ∧
    (hodge * wedge 2 * middleSign * wedge 1 * hodge * middleSign = contract 1 * contract 2 * parity) := by
  decide

private lemma part4_traces :
    (∀ i j k : Fin 3,
      formWeightedTrace oddWeight (wedge i * hodge * middleSign * xTerm j k) =
        formWeightedTrace evenWeight (hodge * wedge i * middleSign * xTerm j k)) ∧
    (∀ i j k : Fin 3,
      formWeightedTrace oddWeight ((hodge * wedge i + wedge i * hodge) * middleSign * xTerm j k) =
        formWeightedTrace (fun _ => 1) (hodge * wedge i * middleSign * xTerm j k)) ∧
    (∀ i j k : Fin 3,
      formWeightedTrace (fun _ => 1) (hodge * wedge i * middleSign * xTerm j k) =
        2 * epsilon i j k) := by
  decide

end OMA.S_mo_315024.Helper

open OMA.S_mo_315024 OMA.S_mo_315024.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_315024.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro R _ derivative gauge
    dsimp only
    have hD : exteriorD derivative + exteriorD gauge =
        exteriorD (fun i => derivative i + gauge i) := by
      simp only [exteriorD, ← Finset.sum_add_distrib, ← block_add_right]
    refine ⟨hD, ?_⟩
    rw [hD]
    simp only [exteriorD, Finset.mul_sum, Finset.sum_mul, block_mul, one_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(part1 i).1]
  · intro R _ d
    dsimp only
    constructor
    · simp only [exteriorD, Finset.sum_mul, Finset.mul_sum, block_mul, mul_one]
      have hS : ∀ i j : Fin 3,
          wedge i * hodge * middleSign * hodge * wedge j * middleSign =
            wedge i * middleSign * wedge j * middleSign := by
        intro i j
        rw [Matrix.mul_assoc (wedge i) hodge middleSign,
          Matrix.mul_assoc (wedge i) (hodge * middleSign) hodge, hodge_middle_hodge]
      obtain ⟨hdiag, h01, h10, h02, h20, h12, h21⟩ := part3_m1
      simp only [hS, Fin.sum_univ_three, hdiag, h01, h10, h02, h20, h12, h21,
        block_zero_left, block_neg_left, zero_add, add_zero]
      simp only [curvature, OMA.S_mo_315024.commutator, block_sub_right]
      abel
    · simp only [exteriorD, Finset.sum_mul, Finset.mul_sum, block_mul, one_mul, mul_one]
      obtain ⟨hdiag, h01, h10, h02, h20, h12, h21⟩ := part3_m2
      simp only [Fin.sum_univ_three, hdiag, h01, h10, h02, h20, h12, h21,
        block_zero_left, block_neg_left, zero_add, add_zero]
      simp only [curvature, OMA.S_mo_315024.commutator, block_sub_right]
      abel
  · intro K _ n i j k a b
    dsimp only
    simp only [block_mul, one_mul, mul_one, ← block_add_left, weightedTrace_block,
      part4_traces.1, part4_traces.2.1, part4_traces.2.2, and_self]
  · intro K L _ _ _ n e a b
    simp only [adjointMatrix]
    rw [← LinearMap.toMatrix_comp e e e, LinearMap.trace_eq_matrix_trace K e]
