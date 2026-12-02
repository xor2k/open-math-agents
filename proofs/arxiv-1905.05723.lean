import OMAStatements.S_arxiv_1905_05723

open OMA.S_arxiv_1905_05723

namespace OMA

private theorem shift_partition {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) : IsPartitionIn m k (seidelShift m k lam) := by
  obtain ⟨hmono, htop, hzero⟩ := h
  unfold seidelShift
  split_ifs with hlt
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j < m
      · have hi : i < m := lt_of_le_of_lt hij hj
        simpa [hi, hj] using Nat.succ_le_succ (hmono hij)
      · simp [hj]
    · change (if 0 < m then lam 0 + 1 else 0) ≤ k
      split <;> omega
    · intro i hi
      simp [Nat.not_lt.mpr hi]
  · exact ⟨fun _ _ hij => hmono (Nat.succ_le_succ hij),
      (hmono (Nat.zero_le _)).trans htop, fun i hi => hzero (i + 1) (by omega)⟩

private theorem iterate_partition {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact shift_partition ih

-- Add the descending staircase to place the rows at positions in a circle.
private def position (m : ℕ) (lam : ℕ → ℕ) (i : ℕ) : ℕ :=
  lam i + (m - 1 - i)

private theorem position_lt {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) {i : ℕ} (hi : i < m) :
    position m lam i < m + k := by
  have := (h.1 (Nat.zero_le i)).trans h.2.1
  unfold position
  omega

private theorem sum_shift_positions {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn (m + 1) k lam) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (m + 1), f (position (m + 1) (seidelShift (m + 1) k lam) i)) =
      ∑ i ∈ Finset.range (m + 1), f ((position (m + 1) lam i + 1) % (m + 1 + k)) := by
  by_cases hlt : lam 0 < k
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hpart := h.1 (Nat.zero_le i)
    have hpos : position (m + 1) lam i + 1 < m + 1 + k := by
      dsimp only [position]
      omega
    rw [Nat.mod_eq_of_lt hpos]
    congr 1
    simp [position, seidelShift, hlt, hi']
    omega
  · have htop : lam 0 = k := le_antisymm h.2.1 (Nat.le_of_not_gt hlt)
    rw [seidelShift, if_neg hlt, Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hpart := (h.1 (Nat.zero_le (i + 1))).trans h.2.1
      have hpos : position (m + 1) lam (i + 1) + 1 < m + 1 + k := by
        unfold position
        omega
      rw [Nat.mod_eq_of_lt hpos]
      congr 1
      dsimp only [position]
      omega
    · have hlast : lam (m + 1) = 0 := h.2.2 _ le_rfl
      have hwrap : position (m + 1) lam 0 + 1 = m + 1 + k := by
        simp [position, htop]
        omega
      rw [hwrap, Nat.mod_self]
      simp [position, hlast]

private theorem sum_iterate_positions {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn (m + 1) k lam) (p : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (m + 1), f (position (m + 1) ((seidelShift (m + 1) k)^[p] lam) i)) =
      ∑ i ∈ Finset.range (m + 1), f ((position (m + 1) lam i + p) % (m + 1 + k)) := by
  induction p generalizing f with
  | zero =>
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Nat.mod_eq_of_lt (position_lt h (Finset.mem_range.mp hi))]
  | succ p ih =>
    rw [Function.iterate_succ_apply', sum_shift_positions (iterate_partition h p),
      ih (fun x => f ((x + 1) % (m + 1 + k)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem sum_rotated_range {x n : ℕ} (hx : x < n) :
    (∑ p ∈ Finset.range n, (x + p) % n) = ∑ p ∈ Finset.range n, p := by
  let _ : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨x, hx⟩
  rw [← Fin.sum_univ_eq_sum_range (fun p => (x + p) % n),
    ← Fin.sum_univ_eq_sum_range (fun p => p)]
  have h := Equiv.sum_comp (Equiv.addLeft a) (fun i : Fin n => i.val)
  change (∑ p : Fin n, (a + p).val) = ∑ p : Fin n, p.val at h
  simpa only [Fin.val_add] using h

private theorem sum_positions (m : ℕ) (lam : ℕ → ℕ) :
    (∑ i ∈ Finset.range m, position m lam i) = size m lam + ∑ i ∈ Finset.range m, i := by
  simp only [position, Finset.sum_add_distrib, size]
  rw [Finset.sum_range_reflect (fun i : ℕ => i) m]

private theorem cast_sum_range {n : ℕ} (hn : 0 < n) :
    ((∑ i ∈ Finset.range n, i : ℕ) : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Finset.sum_range_id_mul_two n)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pred hn] at h
  linarith

private theorem sum_shift_sizes (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
      1 / 2 * k * m * (m + k) := by
  cases m with
  | zero => simp [size]
  | succ m =>
    let n := m + 1 + k
    -- Each initial position visits every residue once over the full range of shifts.
    have hsum :
        (∑ p ∈ Finset.range n, size (m + 1) ((seidelShift (m + 1) k)^[p] lam)) +
          n * (∑ i ∈ Finset.range (m + 1), i) = (m + 1) * (∑ p ∈ Finset.range n, p) := calc
      _ = ∑ p ∈ Finset.range n, ∑ i ∈ Finset.range (m + 1),
          position (m + 1) ((seidelShift (m + 1) k)^[p] lam) i := by
        simp only [sum_positions, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, Nat.nsmul_eq_mul]
      _ = ∑ p ∈ Finset.range n, ∑ i ∈ Finset.range (m + 1),
          (position (m + 1) lam i + p) % n := by
        exact Finset.sum_congr rfl fun p _ => sum_iterate_positions h p id
      _ = ∑ i ∈ Finset.range (m + 1), ∑ p ∈ Finset.range n,
          (position (m + 1) lam i + p) % n := Finset.sum_comm
      _ = ∑ _ ∈ Finset.range (m + 1), ∑ p ∈ Finset.range n, p :=
        Finset.sum_congr rfl fun i hi => sum_rotated_range (position_lt h (Finset.mem_range.mp hi))
      _ = (m + 1) * (∑ p ∈ Finset.range n, p) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    have hq := congrArg (fun x : ℕ => (x : ℚ)) hsum
    simp only [Nat.cast_add, Nat.cast_mul] at hq
    have hn : 0 < n := by dsimp [n]; omega
    rw [cast_sum_range (Nat.succ_pos m), cast_sum_range hn] at hq
    simp only [n, Nat.cast_succ, Nat.cast_add] at hq ⊢
    linear_combination hq

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨sum_shift_sizes m k, ?_⟩
  intro lam mu hlam hmu hlt
  by_contra! hle
  have hn : 0 < m + k := by
    by_contra! hn
    have hm : m = 0 := by omega
    simp [hm, size] at hlt
  have hsum :
      (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu)) <
        ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) :=
    Finset.sum_lt_sum (fun p _ => hle p)
      ⟨0, Finset.mem_range.mpr hn, by simpa using hlt⟩
  have heq := (sum_shift_sizes m k mu hmu).trans (sum_shift_sizes m k lam hlam).symm
  exact hsum.ne (by exact_mod_cast heq)
