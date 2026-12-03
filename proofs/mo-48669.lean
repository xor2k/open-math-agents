import OMAStatements.S_mo_48669
import Mathlib

open OMA.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p % 2 = 0
  · left
    have hdvd : 2 ∣ p := ⟨p / 2, by omega⟩
    rw [Nat.dvd_prime hp] at hdvd
    rcases hdvd with h1 | h2 <;> omega
  · right
    have hp1 : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨((p / 2 : ℕ) : ℤ), by omega⟩
    have hsub : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 := by
      apply Polynomial.sub_dvd_eval_sub
    have hdvd_diff : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := dvd_trans hp1 hsub
    rcases hdvd_diff with ⟨k, hk⟩
    rcases he with ⟨m, hm⟩
    rw [h, hm] at hk
    have hq2 : 2 ∣ q := ⟨q / 2, by omega⟩
    rw [Nat.dvd_prime hq] at hq2
    rcases hq2 with h1 | h2 <;> omega
