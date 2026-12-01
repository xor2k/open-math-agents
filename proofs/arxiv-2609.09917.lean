import OMAStatements.S_arxiv_2609_09917

namespace OMA.P_arxiv_2609_09917

open Finset

private theorem alternating_diagonal (m n : ℕ) (hn : n < m) :
    (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
      ((m - 1 - k).choose (n - k) : ℤ)) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Choosing the smaller subset first reduces this sum to the binomial theorem.
    have hzero : (∑ k ∈ range (n + 1 + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
        ((m - k).choose (n + 1 - k) : ℤ)) = 0 := by
      calc
        _ = (m.choose (n + 1) : ℤ) *
            ∑ k ∈ range (n + 1 + 1), (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k hk
          have hkn : k ≤ n + 1 := Nat.le_of_lt_succ (mem_range.mp hk)
          have hmul : (m.choose (n + 1) : ℤ) * ((n + 1).choose k : ℤ) =
              (m.choose k : ℤ) * ((m - k).choose (n + 1 - k) : ℤ) := by
            exact_mod_cast Nat.choose_mul (n := m) hkn
          rw [mul_assoc, ← hmul, mul_left_comm ((-1 : ℤ) ^ k)]
        _ = 0 := by rw [Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]
    -- Pascal's rule expresses the vanishing sum as two consecutive diagonal sums.
    have hpascal :
        (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
          ((m - k).choose (n + 1 - k) : ℤ)) =
        (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
          ((m - 1 - k).choose (n - k) : ℤ)) +
        (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) *
          ((m - 1 - k).choose (n + 1 - k) : ℤ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hchoose : (m - k).choose (n + 1 - k) =
          (m - 1 - k).choose (n - k) + (m - 1 - k).choose (n + 1 - k) := by
        have htop : m - k = (m - 1 - k) + 1 := by omega
        have hbottom : n + 1 - k = (n - k) + 1 := by omega
        exact htop ▸ hbottom ▸ Nat.choose_succ_succ' (m - 1 - k) (n - k)
      rw [hchoose, Nat.cast_add, mul_add]
    rw [sum_range_succ] at hzero ⊢
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hzero ⊢
    rw [hpascal, ih (by omega)] at hzero
    calc
      _ = -((-1 : ℤ) ^ n) := by linear_combination hzero
      _ = _ := by rw [pow_succ, mul_neg_one]

private theorem diagonal_sum (p c n : ℕ) :
    (∑ k ∈ range (n + 1), ((p + k).choose k : ℤ) * ((c + (n - k)).choose (n - k) : ℤ) *
      (-1) ^ k * ((p + (c + n + 1)).choose (p + k) : ℤ)) =
    ((p + (c + n + 1)).choose p : ℤ) * (-1) ^ n := by
  let m := c + n + 1
  have hn : n < m := by
    dsimp [m]
    omega
  change _ = ((p + m).choose p : ℤ) * (-1) ^ n
  rw [← alternating_diagonal m n hn, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have htop : c + (n - k) = m - 1 - k := by
    dsimp [m]
    omega
  have hmul := Nat.choose_mul (n := p + m) (k := p + k) (s := p) (by omega)
  rw [Nat.choose_symm_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hmul
  have hmul' : ((p + m).choose (p + k) : ℤ) * ((p + k).choose k : ℤ) =
      ((p + m).choose p : ℤ) * (m.choose k : ℤ) := by
    exact_mod_cast hmul
  change ((p + k).choose k : ℤ) * _ * (-1) ^ k * ((p + m).choose (p + k) : ℤ) = _
  rw [htop]
  calc
    _ = (((p + m).choose (p + k) : ℤ) * ((p + k).choose k : ℤ)) *
        ((m - 1 - k).choose (n - k) : ℤ) * (-1) ^ k := by ring
    _ = _ := by rw [hmul']; ring

end OMA.P_arxiv_2609_09917

open OMA.P_arxiv_2609_09917 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b _ha hb
  let p := 2 * b - 1
  have hp (k : ℕ) : 2 * b + k - 1 = p + k := by
    dsimp [p]
    omega
  have hleft := diagonal_sum p (2 * a) 2
  have hright := diagonal_sum p 2 (2 * a)
  have htop : p + (2 * a + 2 + 1) = 2 * a + 2 * b + 2 := by
    dsimp [p]
    omega
  rw [htop] at hleft
  rw [add_comm 2 (2 * a), htop] at hright
  simp only [hp]
  rw [hleft, hright]
  simp [pow_mul]
