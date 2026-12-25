import OMAStatements.S_mo_364650
import Mathlib

namespace OMA_Helpers

theorem zero_of_tower (y : ℕ → ℤ) (h : ∀ n, y n = 3 * y (n+1)) : y 0 = 0 := by
  have h1 : ∀ n, y 0 = 3 ^ n * y n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [ih, h k]; ring
  by_contra h0
  have hd : (3 ^ (y 0).natAbs) ∣ (y 0).natAbs := by
    have h2 : ((3 ^ (y 0).natAbs : ℕ) : ℤ) ∣ y 0 := by
      push_cast
      exact ⟨_, h1 _⟩
    exact Int.natCast_dvd.mp h2
  have h3 := Nat.le_of_dvd (by omega) hd
  have h4 : (y 0).natAbs < 3 ^ (y 0).natAbs := Nat.lt_pow_self (by norm_num)
  omega

theorem pow_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_364650.main := by
  refine ⟨fun _ => 1, fun _ => -1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    norm_num [OMA.S_mo_364650.D]
  · rintro ⟨x, hx⟩
    have h := OMA_Helpers.zero_of_tower (fun n => 2 * x n - 1) (by
      intro n
      have := hx n
      simp only [OMA.S_mo_364650.D] at this
      show 2 * x n - 1 = 3 * (2 * x (n+1) - 1)
      omega)
    have h' : 2 * x 0 - 1 = 0 := h
    omega
  · intro m
    refine ⟨fun n => (3 ^ (m - n) + 1) / 2, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have e1 : n + k + 1 - n = k + 1 := by omega
    have e2 : n + k + 1 - (n + 1) = k := by omega
    have := OMA_Helpers.pow_odd k
    simp only [OMA.S_mo_364650.D, e1, e2, pow_succ]
    omega
  · intro m
    refine ⟨fun n => 3 ^ (m - n), ?_, ?_⟩
    · intro n
      simpa using OMA_Helpers.pow_odd (m - n)
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have e1 : n + k + 1 - n = k + 1 := by omega
      have e2 : n + k + 1 - (n + 1) = k := by omega
      simp only [OMA.S_mo_364650.D, e1, e2, pow_succ]
      ring
  · rintro ⟨z, hz, hD⟩
    have h := OMA_Helpers.zero_of_tower z (by
      intro n
      have := hD n
      simp only [OMA.S_mo_364650.D] at this
      omega)
    have h0 := hz 0
    rw [h] at h0
    norm_num at h0
