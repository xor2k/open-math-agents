import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1
import Mathlib

-- Step OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1: DISPROOF.
-- Counterexample p = 41, n = 35: a 35 = 14560160535796063065607576663689600000000 = 41^2 * m with 41 not dividing m,
-- so (41 - 1) * 2 = 80 > 75 = 35 + (41 - 1) * (Nat.log 41 36 + 1).

namespace OMA.A105751DisproofH1

/-- Real and imaginary parts of the product of (1 + k i) for k = 0..n, as integers. -/
def pr : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((pr n).1 - (n + 1) * (pr n).2, (pr n).2 + (n + 1) * (pr n).1)

lemma prod_eq (n : ℕ) :
    (Finset.range (n + 1)).prod (fun k : ℕ => (1 : ℂ) + (k : ℂ) * Complex.I)
      = ((pr n).1 : ℂ) + ((pr n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [pr]
    push_cast
    linear_combination ((pr n).2 : ℂ) * ((n : ℂ) + 1) * Complex.I_sq

lemma a_eq (n : ℕ) : OeisA105751.a n = (pr n).2 := by
  unfold OeisA105751.a
  simp only
  rw [prod_eq]
  simp

lemma pr35 : (pr 35).2 = 14560160535796063065607576663689600000000 := by
  decide +kernel

lemma val35 : padicValInt 41 (OeisA105751.a 35) = 2 := by
  rw [a_eq, pr35]
  have h : (14560160535796063065607576663689600000000 : ℤ).natAbs
      = 41 ^ 2 * 8661606505530079158600581001600000000 := by decide +kernel
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  unfold padicValInt
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

end OMA.A105751DisproofH1

theorem OMA.disproof : ¬ OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H1 := by
  intro h
  have h1 := h 41 (by norm_num) (by norm_num) 35
  rw [OMA.A105751DisproofH1.val35, Nat.log_of_lt (by norm_num)] at h1
  omega
