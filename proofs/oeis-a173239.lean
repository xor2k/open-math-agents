import OMAStatements.S_oeis_a173239

open scoped BigOperators
open OMA.S_oeis_a173239

/-- Below size `k`, no partition can contain a part equal to `k`.
Adapted from `QDist.cm_zero` in proofs/oeis-a364193.lean. -/
private theorem numParts_of_lt {k m : ℕ} (h : m < k) : numParts k m = 0 := by
  unfold numParts
  exact Finset.sum_eq_zero fun π _ =>
    Multiset.count_eq_zero_of_notMem fun hmem =>
      (Nat.not_le_of_lt h) (Nat.Partition.le_of_mem_parts hmem)

/-- Removing one copy of `k` from each partition that contains it lowers each
multiplicity by one and gives all partitions of the smaller integer.
Adapted from `QDist.cm_rec` in proofs/oeis-a364193.lean. -/
private theorem numParts_step {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    numParts k m = numParts k (m - k) + p (m - k) := by
  classical
  let e := Nat.Partition.partitionWithPartEquiv hk hkm
  calc
    numParts k m =
        ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition m => k ∈ π.parts),
          π.parts.count k := by
      unfold numParts
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun π _ => by
        split_ifs with h
        · rfl
        · exact Multiset.count_eq_zero_of_notMem h
    _ = ∑ π : {π : Nat.Partition m // k ∈ π.parts}, π.val.parts.count k := by
      apply Finset.sum_subtype
      simp
    _ = ∑ π : Nat.Partition (m - k), (π.parts.count k + 1) := by
      symm
      apply Fintype.sum_equiv e.symm
      intro π
      simp [e]
    _ = numParts k (m - k) + p (m - k) := by
      rw [Finset.sum_add_distrib]
      simp [numParts, p]

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  intro k n hk
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcount : numParts k (n + k) = numParts k n + p n := by
      simpa using numParts_step hk (Nat.le_add_left k n)
    rw [hcount]
    by_cases hkn : k ≤ n
    · have hstep : rowSum k n = rowSum k (n - k) + p n := by
        unfold rowSum
        rw [Nat.div_eq_sub_div (by omega : 0 < k) hkn, Finset.sum_range_succ']
        simp only [T, Nat.mul_zero, Nat.sub_zero, add_left_inj]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_sub, Nat.add_comm k]
      rw [hstep, ih (n - k) (by omega), Nat.sub_add_cancel hkn]
    · simp [rowSum, T, Nat.div_eq_of_lt (Nat.lt_of_not_ge hkn),
        numParts_of_lt (Nat.lt_of_not_ge hkn)]
