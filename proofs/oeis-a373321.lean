import OMAStatements.S_oeis_a373321

namespace OMA.A373321Proof

open OMA.S_oeis_a373321

private theorem letters_sum_le (s : String) : (letters s).sum ≤ 26 * s.length := by
  unfold letters
  rw [← String.length_toList]
  induction s.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have hc : min 26 (c.toNat - 64) ≤ 26 := min_le_left _ _
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem threeDigits_certificate :
    ((List.range 1000).all fun n =>
      decide ((threeDigits n false).sum ≤ 401) &&
      decide ((threeDigits n true).sum ≤ 401)) = true := by
  decide +kernel

private theorem threeDigits_sum_le {n : ℕ} (hn : n < 1000) (p : Bool) :
    (threeDigits n p).sum ≤ 401 := by
  have h := List.all_eq_true.mp threeDigits_certificate n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases p
  · exact h.1
  · exact h.2

private theorem group_zero_sum_le (scale : ℕ → String) {n : ℕ} (hn : n < 1000) :
    (group scale n 0).sum ≤ 401 := by
  by_cases hz : n = 0
  · simp [group, hz]
  · simpa [group, hz] using threeDigits_sum_le hn true

private theorem group_one_sum_le (scale : ℕ → String) {n : ℕ} (hn : n < 1000) :
    (group scale n 1).sum ≤ 452 := by
  by_cases hz : n = 0
  · simp [group, hz]
  by_cases ho : n = 1
  · simp [group, ho, mille]
  · have h := threeDigits_sum_le hn false
    simp [group, hz, ho, List.sum_append, mille]
    omega

private theorem group_sum_le (scale : ℕ → String)
    (hscale : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    {n : ℕ} (hn : n < 1000) (k : ℕ) :
    (group scale n k).sum ≤ 1000 + 520 * k := by
  match k with
  | 0 => exact (group_zero_sum_le scale hn).trans (by decide)
  | 1 => exact (group_one_sum_le scale hn).trans (by decide)
  | k + 2 =>
    by_cases hz : n = 0
    · simp [group, hz]
    have hd := threeDigits_sum_le hn true
    have hl := letters_sum_le (scale (k + 2))
    have hs := hscale (k + 2) (by omega)
    simp only [group, hz, if_false, List.sum_append]
    split <;> simp <;> omega

/-- A bound for the sum of letter ranks in a spelling whose lowest group has index `k`. -/
private theorem spelling_sum_le (scale : ℕ → String)
    (hscale : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n k : ℕ) :
    (spelling scale n k).sum ≤ (1000 + 520 * k) * n := by
  rw [spelling]
  split
  · simp
  · rename_i hn
    rw [List.sum_append]
    have hq := spelling_sum_le scale hscale (n / 1000) (k + 1)
    have hg := group_sum_le scale hscale (Nat.mod_lt n (by decide : 0 < 1000)) k
    calc
      _ ≤ (1000 + 520 * (k + 1)) * (n / 1000) + (1000 + 520 * k) :=
        Nat.add_le_add hq hg
      _ ≤ (1000 + 520 * k) * (2 * (n / 1000) + 1) := by
        rw [Nat.mul_add (1000 + 520 * k), ← Nat.mul_assoc, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ (1000 + 520 * k) * n := Nat.mul_le_mul_left _ (by omega)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Once there are at least four digits, the total rank sum is smaller than the number. -/
private theorem spelling_sum_lt (scale : ℕ → String)
    (hscale : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    {n : ℕ} (hn : 1000 ≤ n) : (spelling scale n 0).sum < n := by
  have hn0 : n ≠ 0 := by omega
  have hq0 : n / 1000 ≠ 0 := by omega
  rw [spelling, if_neg hn0, spelling, if_neg hq0, List.sum_append, List.sum_append]
  change (spelling scale (n / 1000 / 1000) 2).sum +
    (group scale (n / 1000 % 1000) 1).sum + (group scale (n % 1000) 0).sum < n
  have h0 := group_zero_sum_le scale (Nat.mod_lt n (by decide : 0 < 1000))
  have h1 := group_one_sum_le scale (Nat.mod_lt (n / 1000) (by decide : 0 < 1000))
  have h2 := spelling_sum_le scale hscale (n / 1000 / 1000) 2
  change (spelling scale (n / 1000 / 1000) 2).sum ≤ 2040 * (n / 1000 / 1000) at h2
  by_cases h : n / 1000 / 1000 = 0 <;> omega

private theorem cut_dist_le_sum (l : List ℕ) (i : ℕ) :
    Nat.dist (l.take i).sum (l.drop i).sum ≤ l.sum := by
  have hsum : (l.take i).sum + (l.drop i).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  unfold Nat.dist
  omega

private def hasCut (n : ℕ) (l : List ℕ) : Bool :=
  (List.range (l.length + 1)).any fun i => Nat.dist (l.take i).sum (l.drop i).sum == n

private theorem hasCut_spec (n : ℕ) (l : List ℕ) :
    hasCut n l = true ↔ ∃ i ≤ l.length, Nat.dist (l.take i).sum (l.drop i).sum = n := by
  simp [hasCut, List.mem_range]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cuts_certificate :
    ((List.range' 1 999).all fun n =>
      (hasCut n (threeDigits n true) == listed.contains n)) = true := by
  decide +kernel

private theorem small_cuts {n : ℕ} (hn : n < 1000) (hn0 : 0 < n) :
    (∃ i ≤ (threeDigits n true).length,
      Nat.dist ((threeDigits n true).take i).sum ((threeDigits n true).drop i).sum = n) ↔
      n ∈ listed := by
  have hmem : n ∈ List.range' 1 999 := List.mem_range'_1.mpr ⟨hn0, hn⟩
  have h := List.all_eq_true.mp cuts_certificate n hmem
  rw [← hasCut_spec, beq_iff_eq.mp h]
  exact List.contains_iff_mem

end OMA.A373321Proof

open OMA.A373321Proof OMA.S_oeis_a373321 in
theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hscale n hn
  by_cases hs : n < 1000
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hdiv : n / 1000 = 0 := Nat.div_eq_of_lt hs
    have hspell : spelling scale n 0 = threeDigits n true := by
      rw [spelling, if_neg hn0, hdiv, spelling]
      simp [group, hn0, Nat.mod_eq_of_lt hs]
    rw [hspell]
    exact small_cuts hs hn
  · have hsum := spelling_sum_lt scale hscale (by omega : 1000 ≤ n)
    constructor
    · rintro ⟨i, _, hi⟩
      have h := cut_dist_le_sum (spelling scale n 0) i
      omega
    · intro h
      simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at h
      omega

