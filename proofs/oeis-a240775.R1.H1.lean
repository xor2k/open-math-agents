import OMAReductions.R_oeis_a240775_R1
import Mathlib

/-! Residues `2, 3` modulo `5`.

Even `n`, `n ≡ 3 (mod 4)`, `n ≡ 2 (mod 3)` and `n ≡ 5 (mod 8)` are covered by the identities of
the reduction, and multiples of `3` follow from `4 / 3 = 1 / 1 + 1 / 4 + 1 / 12`. What remains is
`n ≡ 1 (mod 24)`, hence `n ≡ 97` or `73 (mod 120)`. Two more identities finish:
* `n = 20 u + 17`: `4 / n = 1 / (5 (u + 1)) + 1 / (2 (u + 1) n) + 1 / (10 (u + 1) n)`;
* `n = 40 s + 33`: `4 / n = 1 / (10 (s + 1)) + 1 / (2 (s + 1) n) + 1 / (5 (s + 1) n)`. -/

namespace A240775H1

open OMA.R_oeis_a240775_R1

lemma sol_three : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / ((3 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) :=
  ⟨1, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma sol_mod20 (u : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((20 * u + 17 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨5 * (u + 1), 2 * (u + 1) * (20 * u + 17), 10 * (u + 1) * (20 * u + 17), by omega,
    by positivity, by positivity, ?_⟩
  have h1 : ((u : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (20 * (u : ℚ) + 17) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma sol_mod40 (s : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((40 * s + 33 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨10 * (s + 1), 2 * (s + 1) * (40 * s + 33), 5 * (s + 1) * (40 * s + 33), by omega,
    by positivity, by positivity, ?_⟩
  have h1 : ((s : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (40 * (s : ℚ) + 33) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem main : OMA.R_oeis_a240775_R1.H1 := by
  intro n hn h5
  by_cases c2 : n % 2 = 0
  · have e : n = 2 * (n / 2) := by omega
    rw [e]
    exact sol_even (n / 2) (by omega)
  by_cases c4 : n % 4 = 3
  · have e : n = 4 * (n / 4) + 3 := by omega
    rw [e]
    exact sol_mod4 (n / 4)
  by_cases c3 : n % 3 = 2
  · have e : n = 3 * (n / 3) + 2 := by omega
    rw [e]
    exact sol_mod3 (n / 3)
  by_cases c8 : n % 8 = 5
  · have e : n = 8 * (n / 8) + 5 := by omega
    rw [e]
    exact sol_mod8 (n / 8)
  by_cases c0 : n % 3 = 0
  · have e : n = 3 * (n / 3) := by omega
    rw [e]
    exact sol_mul (m := 3) (k := n / 3) (by omega) sol_three
  have h8 : n % 8 = 1 := by omega
  clear c2 c4 c8
  rcases h5 with h5 | h5
  · obtain ⟨u, rfl⟩ : ∃ u, n = 20 * u + 17 := ⟨n / 20, by omega⟩
    exact sol_mod20 u
  · obtain ⟨s, rfl⟩ : ∃ s, n = 40 * s + 33 := ⟨n / 40, by omega⟩
    exact sol_mod40 s

end A240775H1

theorem OMA.solution : OMA.R_oeis_a240775_R1.H1 := A240775H1.main
