import OMAStatements.S_arxiv_2501_00250
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.S_arxiv_2501_00250

private theorem sum_residues (a : ℤ) (n : ℕ) [NeZero n] (ha : IsCoprime a (n : ℤ)) :
    (∑ i ∈ Finset.range n, (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ)) =
      ∑ i ∈ Finset.range n, (i : ℚ) := by
  let e : Equiv.Perm (ZMod n) := Units.mulLeft (ZMod.unitOfIsCoprime a ha)
  refine Finset.sum_nbij' (fun i => (e (i : ZMod n)).val)
    (fun i => (e.symm (i : ZMod n)).val) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro i _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro i hi
    rw [ZMod.natCast_zmod_val, e.symm_apply_apply, ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
  · intro i hi
    rw [ZMod.natCast_zmod_val, e.apply_symm_apply, ZMod.val_cast_of_lt (Finset.mem_range.mp hi)]
  · intro i _
    change _ = (((a : ZMod n) * (i : ZMod n)).val : ℚ)
    have h := ZMod.val_intCast (n := n) (a * (i : ℤ))
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) h.symm

private theorem range_sums (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 ∧
    (∑ i ∈ Finset.range n, (i : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    constructor
    · rw [Finset.sum_range_succ, Nat.cast_succ, ih.1]
      ring
    · rw [Finset.sum_range_succ, Nat.cast_succ, ih.2]
      ring

private theorem centered_sum (a : ℤ) (n : ℕ) [NeZero n] (ha : IsCoprime a (n : ℤ)) :
    dedekind a n =
      (∑ i ∈ Finset.range n, (i : ℚ) * (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ)) /
        (n : ℚ) ^ 2 - ((n : ℚ) - 1) / 4 := by
  let r (i : ℕ) : ℚ := ((a * (i : ℤ)) % (n : ℤ) : ℤ)
  change (∑ i ∈ Finset.range n, ((i : ℚ) / n - 1 / 2) * (r i / n - 1 / 2)) - 1 / 4 =
    (∑ i ∈ Finset.range n, (i : ℚ) * r i) / (n : ℚ) ^ 2 - ((n : ℚ) - 1) / 4
  have hterm (i : ℕ) : ((i : ℚ) / n - 1 / 2) * (r i / n - 1 / 2) =
      (i : ℚ) * r i / (n : ℚ) ^ 2 - (i : ℚ) / (2 * (n : ℚ)) -
        r i / (2 * (n : ℚ)) + 1 / 4 := by ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hr : (∑ i ∈ Finset.range n, r i) = ∑ i ∈ Finset.range n, (i : ℚ) :=
    sum_residues a n ha
  rw [hr, (range_sums n).1]
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

end OMA.S_arxiv_2501_00250

open OMA.S_arxiv_2501_00250

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00250.main := by
  intro k a n ha
  have hn : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn⟩
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let q (i : ℕ) : ℤ := a * (i : ℤ) / (n : ℤ)
  let Q : ℤ := ∑ i ∈ Finset.range n, (i : ℤ) * q i
  have hweighted :
      (∑ i ∈ Finset.range n, (i : ℚ) * (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ)) =
        (a : ℚ) * (∑ i ∈ Finset.range n, (i : ℚ) ^ 2) - (n : ℚ) * (Q : ℚ) := by
    push_cast [Q]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) =
        (a : ℚ) * (i : ℚ) - (n : ℚ) * (q i : ℚ) := by
      exact_mod_cast eq_sub_of_add_eq (Int.emod_add_mul_ediv (a * (i : ℤ)) (n : ℤ))
    rw [hdiv]
    ring
  refine ⟨a * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) - 6 * Q - 3 * (n : ℤ) * (k : ℤ), ?_, ?_⟩
  · rw [centered_sum a n ha, hweighted, (range_sums n).2]
    push_cast
    have hodd : (n : ℚ) = 2 * (k : ℚ) + 1 := by norm_num [n]
    field_simp
    rw [hodd]
    ring
  · push_cast
    have hfactor : ∀ z : ZMod 3, (z - 1) * (2 * z - 1) = if z = 0 then 1 else 0 := by
      decide
    simp only [show (6 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide,
      zero_mul, sub_zero, mul_assoc, hfactor, ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp
