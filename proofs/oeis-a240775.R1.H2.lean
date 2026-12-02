import OMAReductions.R_oeis_a240775_R1
import Mathlib

/-! Erdős–Straus for `n ≡ 3, 5, 6 (mod 7)` via explicit identities:

* `n = 7m + 3`: `4/n = 1/(2m+1) + 1/(2n) + 1/(2n(2m+1))`;
* `n = 7m + 5`: `4/n = 1/(2(m+1)) + 1/(2n) + 1/(n(m+1))`;
* `n = 7m + 6`: `4/n = 1/(2(m+1)) + 1/(2n) + 1/(2n(m+1))`. -/

namespace A240775H2

lemma case3 (m : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((7 * m + 3 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨2 * m + 1, 2 * (7 * m + 3), 2 * (7 * m + 3) * (2 * m + 1), by omega, by omega,
    by positivity, ?_⟩
  have h1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (7 * (m : ℚ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma case5 (m : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((7 * m + 5 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨2 * (m + 1), 2 * (7 * m + 5), (7 * m + 5) * (m + 1), by omega, by omega,
    by positivity, ?_⟩
  have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (7 * (m : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma case6 (m : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((7 * m + 6 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨2 * (m + 1), 2 * (7 * m + 6), 2 * (7 * m + 6) * (m + 1), by omega, by omega,
    by positivity, ?_⟩
  have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (7 * (m : ℚ) + 6) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end A240775H2

theorem OMA.solution : OMA.R_oeis_a240775_R1.H2 := by
  intro n _ h
  rcases h with h | h | h
  · have e : n = 7 * (n / 7) + 3 := by omega
    rw [e]; exact A240775H2.case3 _
  · have e : n = 7 * (n / 7) + 5 := by omega
    rw [e]; exact A240775H2.case5 _
  · have e : n = 7 * (n / 7) + 6 := by omega
    rw [e]; exact A240775H2.case6 _
