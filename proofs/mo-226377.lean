import OMAStatements.S_mo_226377
import Mathlib

open OMA.S_mo_226377

private lemma mass_nonneg {n : ℕ} (A : Tree n) (rank out : Order n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ A.mass rank p out := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  induction A with
  | leaf result =>
    simp only [Tree.mass]
    split <;> positivity
  | ask i j distinct yes no ih_yes ih_no =>
    simp only [Tree.mass]
    split
    · exact add_nonneg (mul_nonneg hq ih_yes) (mul_nonneg hp0 ih_no)
    · exact add_nonneg (mul_nonneg hp0 ih_yes) (mul_nonneg hq ih_no)

/-- The expected reward at a node is the weighted sum of the two subtree expectations. -/
private lemma sum_mass_reward {n : ℕ} (A : Tree n) (rank : Order n) (p : ℝ)
    (reward : Order n → ℝ) :
    (∑ out, A.mass rank p out * reward out) = A.traverse rank p reward := by
  classical
  induction A with
  | leaf result => simp [Tree.mass, OMA.S_mo_226377.Tree.traverse, ite_mul]
  | ask i j distinct yes no ih_yes ih_no =>
    by_cases h : rank i < rank j <;>
      simp only [Tree.mass, OMA.S_mo_226377.Tree.traverse, h, if_true, if_false, add_mul,
        mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ih_yes, ih_no]

private lemma sum_mass {n : ℕ} (A : Tree n) (rank : Order n) (p : ℝ) :
    (∑ out, A.mass rank p out) = 1 := by
  have h : A.traverse rank p (fun _ => 1) = 1 := by
    induction A with
    | leaf result => rfl
    | ask i j distinct yes no ih_yes ih_no =>
      simp only [OMA.S_mo_226377.Tree.traverse, ih_yes, ih_no, mul_one]
      split <;> ring
  simpa only [mul_one] using (sum_mass_reward A rank p (fun _ => 1)).trans h

private lemma expected_eq_traverse {n : ℕ} (A : Tree n) (m : ℕ) (p : ℝ) :
    expected A m p = (∑ rank : Order n, A.traverse rank p (fun out => overlap m rank out)) /
      (Fintype.card (Order n) : ℝ) := by
  simp only [expected, sum_mass_reward]

private lemma expected_eq_of_traverse_const {n m : ℕ} (A : Tree n) {p c : ℝ}
    (h : ∀ rank, A.traverse rank p (fun out => overlap m rank out) = c) :
    expected A m p = c := by
  rw [expected_eq_traverse]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Order n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Order n)
  exact mul_div_cancel_left₀ c hcard

private def swapTwo : Order 2 := Equiv.swap 0 1

/-- The two orders are the identity and the transposition, as in `proofs/mo-126666.lean`. -/
private lemma order_two_cases (rank : Order 2) :
    rank = Equiv.refl (Fin 2) ∨ rank = swapTwo := by
  have orders : (Finset.univ : Finset (Order 2)) = {Equiv.refl (Fin 2), swapTwo} :=
    by decide +kernel
  have hrank := Finset.mem_univ rank
  rwa [orders, Finset.mem_insert, Finset.mem_singleton] at hrank

private def askTwo (yes no : Tree 2) : Tree 2 :=
  .ask 0 1 (by decide) yes no

private def singleComparison : Tree 2 :=
  askTwo (.leaf (Equiv.refl _)) (.leaf swapTwo)

/-- Take a third comparison to break a tie between the first two. -/
private def majorityComparison : Tree 2 :=
  askTwo (askTwo (.leaf (Equiv.refl _)) singleComparison)
    (askTwo singleComparison (.leaf swapTwo))

private lemma single_correct : Correct singleComparison := by
  intro rank i
  rcases order_two_cases rank with rfl | rfl <;>
    simp [singleComparison, askTwo, Tree.run, swapTwo]

private lemma majority_correct : Correct majorityComparison := by
  intro rank i
  have h : majorityComparison.run rank = singleComparison.run rank := by
    by_cases h : rank 0 < rank 1 <;>
      simp [majorityComparison, singleComparison, askTwo, Tree.run, h]
  rw [h]
  exact single_correct rank i

/-- For two items, the prefix overlap is one exactly when the output has no inversion. -/
private lemma overlap_one (rank out : Order 2) :
    overlap 1 rank out = if rank (out 0) = 0 then 1 else 0 := by
  by_cases h : rank (out 0) = 0 <;>
    simp [overlap, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton,
      Fin.val_eq_zero_iff, h]

private lemma single_traverse (p : ℝ) (rank : Order 2) :
    singleComparison.traverse rank p (fun out => overlap 1 rank out) = 1 - p := by
  rcases order_two_cases rank with rfl | rfl <;>
    norm_num [singleComparison, askTwo, OMA.S_mo_226377.Tree.traverse, overlap_one,
      swapTwo, Fin.zero_lt_one]

private lemma majority_traverse (p : ℝ) (rank : Order 2) :
    majorityComparison.traverse rank p (fun out => overlap 1 rank out) =
      1 - 3 * p ^ 2 + 2 * p ^ 3 := by
  rcases order_two_cases rank with rfl | rfl <;>
    norm_num [majorityComparison, singleComparison, askTwo, OMA.S_mo_226377.Tree.traverse,
      overlap_one, swapTwo, Fin.zero_lt_one] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  constructor
  · intro n m _ A _ p hp0 hp1
    exact ⟨fun rank => ⟨fun out => mass_nonneg A rank out p hp0 hp1, sum_mass A rank p⟩,
      expected_eq_traverse A m p⟩
  · refine ⟨singleComparison, majorityComparison, single_correct, majority_correct, ?_⟩
    intro p hp0 hpHalf
    rw [expected_eq_of_traverse_const singleComparison (single_traverse p),
      expected_eq_of_traverse_const majorityComparison (majority_traverse p)]
    have hdiff : 0 < p * (1 - p) * (1 - 2 * p) :=
      mul_pos (mul_pos hp0 (by linarith)) (by linarith)
    exact ⟨rfl, rfl, by nlinarith only [hdiff]⟩
