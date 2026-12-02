import OMAStatements.S_mo_361395
import Mathlib

namespace OMAH361395
open OMA.S_mo_361395

def U {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n+1)).filter (fun x => ∑ i, a i * x i = n)

lemma le_of_sum {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (x : Fin k → ℕ) (i : Fin k) :
    x i ≤ ∑ j, a j * x j := by
  calc x i ≤ a i * x i := Nat.le_mul_of_pos_left _ (ha i)
    _ ≤ ∑ j, a j * x j := Finset.single_le_sum (f := fun j => a j * x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma coeU {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    ((U a n : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)) = {x | ∑ i, a i * x i = n} := by
  ext x
  simp only [U, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; refine ⟨fun i => ?_, h⟩
    have := le_of_sum a ha x i; rw [h] at this; omega

lemma f_nat {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) : f a n = (U a n).card := by
  unfold f
  rw [← Set.ncard_coe_finset, coeU a ha]
  congr 1; ext x; simp only [Set.mem_setOf_eq]; exact Nat.cast_inj

lemma f_neg {k : ℕ} (a : Fin k → ℕ) (m : ℤ) (hm : m < 0) : f a m = 0 := by
  unfold f
  convert Set.ncard_empty (Fin k → ℕ)
  ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h; have := Int.natCast_nonneg (∑ i, a i * x i); omega

lemma sumA {k : ℕ} (a : Fin k → ℕ) (A : Finset (Fin k)) (d : ℕ) (x : Fin k → ℕ) :
    ∑ i, a i * (x i + if i ∈ A then d + 1 else 0) = ∑ i, a i * x i + (d+1) * ∑ i ∈ A, a i := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

lemma lowerA {k : ℕ} (a : Fin k → ℕ) (A : Finset (Fin k)) (d : ℕ) (x : Fin k → ℕ)
    (hx : ∀ i ∈ A, d < x i) : (d+1) * ∑ i ∈ A, a i ≤ ∑ i, a i * x i := by
  calc (d+1) * ∑ i ∈ A, a i = ∑ i ∈ A, a i * (d+1) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ A, a i * x i := Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hx i hi)
    _ ≤ ∑ i, a i * x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma keyA {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (c d : ℕ) (A : Finset (Fin k)) :
    (((U a c).filter (fun x => ∀ i ∈ A, d < x i)).card : ℤ) = (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
  classical
  by_cases hc : (d+1) * ∑ i ∈ A, a i ≤ c
  · obtain ⟨n, hn⟩ : ∃ n, c = n + (d+1) * ∑ i ∈ A, a i := ⟨c - (d+1) * ∑ i ∈ A, a i, by omega⟩
    have : ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) = (n : ℤ) := by rw [hn]; push_cast; ring
    rw [this, f_nat a ha n]
    congr 1
    symm
    apply Finset.card_nbij' (fun x i => x i + if i ∈ A then d + 1 else 0)
      (fun y i => y i - if i ∈ A then d + 1 else 0)
    · intro x hx
      simp only [U, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp only [hi, if_true]; omega⟩
      · have := le_of_sum a ha (fun i => x i + if i ∈ A then d + 1 else 0) i
        rw [sumA, hx.2, ← hn] at this; exact Nat.lt_succ_of_le this
      · rw [sumA, hx.2, ← hn]
    · intro y hy
      simp only [U, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy ⊢
      have hy' : (fun i => (y i - if i ∈ A then d + 1 else 0) + if i ∈ A then d + 1 else 0) = y := by
        funext i; by_cases hi : i ∈ A
        · have := hy.2 i hi; simp [hi]; omega
        · simp [hi]
      have hs := sumA a A d (fun i => y i - if i ∈ A then d + 1 else 0)
      try simp only at hs
      have hp : ∀ i, (y i - if i ∈ A then d + 1 else 0) + (if i ∈ A then d + 1 else 0) = y i := fun i => congrFun hy' i
      simp only [hp] at hs
      rw [hy.1.2, hn] at hs
      have hs' : ∑ i, a i * (y i - if i ∈ A then d + 1 else 0) = n := by omega
      refine ⟨fun i => ?_, hs'⟩
      have := le_of_sum a ha (fun i => y i - if i ∈ A then d + 1 else 0) i
      rw [hs'] at this; exact Nat.lt_succ_of_le this
    · intro x _; funext i; simp
    · intro y hy
      simp only [U, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
      funext i; by_cases hi : i ∈ A
      · have := hy.2 i hi; simp [hi]; omega
      · simp [hi]
  · have hc' : ((c:ℕ):ℤ) < (((d+1) * ∑ i ∈ A, a i : ℕ) : ℤ) := by exact_mod_cast (not_le.1 hc)
    push_cast at hc'
    rw [f_neg a _ (by linarith)]
    rw [Nat.cast_inj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hA
    have h1 := lowerA a A d x hA
    simp only [U, Finset.mem_filter] at hx
    omega

lemma pw {k : ℕ} (B : Finset (Fin k)) : (if B = ∅ then 1 else 0 : ℤ) =
    ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℤ) ^ A.card * (if A ⊆ B then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : (Finset.univ : Finset (Fin k)).powerset.filter (fun A => A ⊆ B) = B.powerset := by
    ext A; simp
  rw [this, Finset.sum_powerset_neg_one_pow_card]

end OMAH361395

theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by
  classical
  intro k d c a ha
  have hset : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
      (((OMAH361395.U a c).filter (fun x => ∀ i, x i ≤ d) : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)) := by
    ext x
    have := congrArg (fun s : Set (Fin k → ℕ) => x ∈ s) (OMAH361395.coeU a ha c)
    simp only [Finset.mem_coe, Set.mem_setOf_eq, eq_iff_iff] at this
    simp only [Finset.coe_filter, Set.mem_setOf_eq, this]; tauto
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  have h1 : ∀ x : Fin k → ℕ, (if ∀ i, x i ≤ d then 1 else 0 : ℤ) =
      ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℤ) ^ A.card * (if ∀ i ∈ A, d < x i then 1 else 0) := by
    intro x
    have e1 : (∀ i, x i ≤ d) ↔ Finset.univ.filter (fun i => d < x i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; simp
    have e2 : ∀ A : Finset (Fin k), (∀ i ∈ A, d < x i) ↔ A ⊆ Finset.univ.filter (fun i => d < x i) := by
      intro A; constructor
      · intro h i hi; simp [h i hi]
      · intro h i hi; have := h hi; simpa using this
    simp only [e1, e2]
    exact OMAH361395.pw _
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, ← OMAH361395.keyA a ha c d A, Finset.card_filter]
  push_cast; rfl
