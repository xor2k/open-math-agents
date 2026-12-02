import OMAStatements.S_oeis_a108317
import Mathlib

namespace OMA.S_oeis_a108317

lemma rd_succ (n k : ℕ) :
    repeatDigits n (k+1) = n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
  unfold repeatDigits
  rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.ofDigits_digits]

lemma key (n p : ℕ) (hp : p.Prime) (h1 : 10 ^ (Nat.digits 10 n).length % p = 1)
    (h2 : (n + 1) % p = 0) (hnp : p < n) :
    ∀ k : ℕ, 0 < k → ¬ (repeatDigits n k + k).Prime := by
  have hdiv : ∀ k, p ∣ repeatDigits n k + k := by
    obtain ⟨q, hq⟩ : ∃ q, 10 ^ (Nat.digits 10 n).length = p * q + 1 := ⟨10 ^ (Nat.digits 10 n).length / p, by
      have := Nat.div_add_mod (10 ^ (Nat.digits 10 n).length) p
      omega⟩
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h2
    intro k
    induction k with
    | zero => simp [repeatDigits]
    | succ k ih =>
      rw [rd_succ, hq]
      obtain ⟨c, hc⟩ := ih
      refine ⟨m + c + q * repeatDigits n k, ?_⟩
      have : n = p * m - 1 := by omega
      have h1 : 1 ≤ p * m := by omega
      zify [h1] at *
      push_cast at *
      nlinarith [hc]
  intro k hk hpr
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hdiv _)
  have : n ≤ repeatDigits n (j+1) := by rw [rd_succ]; omega
  omega

theorem zeros_aux :
    ∀ n ∈ ({5, 8, 11, 14, 17, 20, 21, 23, 26, 29, 32, 35, 38, 41, 43, 44, 47, 50, 53, 54, 56,
        59, 62, 65, 68, 71, 74, 76, 77} : Finset ℕ),
      ∀ k : ℕ, 0 < k → ¬ (repeatDigits n k + k).Prime := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  first
  | (refine key _ 3 Nat.prime_three ?_ ?_ ?_ <;> norm_num; done)
  | (refine key _ 11 (by norm_num) ?_ ?_ ?_ <;> norm_num; done)

end OMA.S_oeis_a108317

theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := OMA.S_oeis_a108317.zeros_aux
