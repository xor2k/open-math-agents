import OMAStatements.S_mo_462247
import Mathlib

private lemma succ_mul_choose (m k : ℕ) :
    (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (m + 1) (k + 1)]
      simp only [Nat.succ_eq_add_one]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
        Nat.choose_succ_succ m k
      calc
        (k + 1 + 1) * ((m + 1).choose (k + 1) + (m + 1).choose (k + 1 + 1))
            = (k + 1) * (m + 1).choose (k + 1) + (m + 1).choose (k + 1) +
                (k + 1 + 1) * (m + 1).choose (k + 1 + 1) := by ring
        _ = (m + 1) * m.choose k + (m + 1).choose (k + 1) + (m + 1) * m.choose (k + 1) := by
          rw [h1, h2]
        _ = (m + 1) * (m.choose k + m.choose (k + 1)) + (m + 1).choose (k + 1) := by ring
        _ = (m + 1) * (m + 1).choose (k + 1) + (m + 1).choose (k + 1) := by rw [← h3]
        _ = (m + 1 + 1) * (m + 1).choose (k + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h1 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have ha : (n + 1) * Nat.choose (2 * n + 1 + 1) (n + 1) = (2 * n + 2) * Nat.choose (2 * n + 1) n := by
      simpa [add_assoc] using succ_mul_choose (2 * n + 1) n
    have hb : (n + 1) * Nat.choose (2 * n + 1) (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n :=
      succ_mul_choose (2 * n) n
    have hsym : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
      congr 1
      omega
    have heq : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [heq, ha, hsym]
    linarith [hb]
  refine ⟨h1, ?_⟩
  calc
    (n + 1) ^ 2 * Nat.choose (2 * (n + 1)) (n + 1) ^ 2
        = ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
    _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) ^ 2 := by rw [h1]
    _ = 4 * (2 * n + 1) ^ 2 * Nat.choose (2 * n) n ^ 2 := by ring
