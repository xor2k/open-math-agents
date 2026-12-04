import OMAStatements.S_mo_421224
import Mathlib
open OMA.S_mo_421224
open MvPolynomial
open scoped BigOperators

lemma oma421_coeff (p : P) (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    coeff d (pderiv i p) = (d i + 1 : ℂ) * coeff (d + Finsupp.single i 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m a =>
    rw [pderiv_monomial]
    by_cases h : m = d + Finsupp.single i 1
    · subst m
      simp [coeff_monomial, Finsupp.add_apply, add_comm, mul_comm]
    · have h' : m - Finsupp.single i 1 ≠ d ∨ m i = 0 := by
        by_cases hi : m i = 0
        · exact Or.inr hi
        · left
          intro hm
          apply h
          ext j
          have hh := DFunLike.congr_fun hm j
          rw [Finsupp.add_apply]
          by_cases hj : j = i
          · subst j
            simp at hh ⊢
            omega
          · simpa [Finsupp.single_eq_of_ne hj] using hh
      rcases h' with hd | hi
      · simp [coeff_monomial, h, hd]
      · simp [coeff_monomial, h, hi]
lemma oma421_xmul (p : P) (i : Fin 3) (d : Fin 3 →₀ ℕ) (h : d i = 0) :
    coeff d (X i * p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial m a =>
    have hd : Finsupp.single i 1 + m ≠ d := by
      intro he
      have hh := DFunLike.congr_fun he i
      simp [h] at hh
    change coeff d (monomial (Finsupp.single i 1) 1 * monomial m a) = 0
    rw [monomial_mul]
    simp [coeff_monomial, hd]
lemma oma421_lap1 : lap ((X 1 : P)^3) = 0 := by
  simp [lap, Derivation.leibniz_pow]
lemma oma421_lap2 : lap ((X 2 : P)^3) = 0 := by
  simp [lap, Derivation.leibniz_pow, Derivation.leibniz]
  rw [show (3 : P) = (1 : P) + 1 + 1 by norm_num]
  simp
lemma oma421_nonzero : coeff (Finsupp.single 1 3) ((X 1 : P)^3) = 1 := by
  simp [coeff_X_pow]

def oma421_freq : Freq := fun j => if j = 0 then 1 else 0

lemma oma421_freq_ne : oma421_freq ≠ -oma421_freq := by
  intro h
  have hh := congrFun h (0 : Fin 3)
  norm_num [oma421_freq] at hh

lemma oma421_symbol : symbol oma421_freq = X 0 := by
  have h0 : oma421_freq 0 = 1 := by decide
  have h1 : oma421_freq 1 = 0 := by decide
  have h2 : oma421_freq 2 = 0 := by decide
  simp [symbol, h0, h1, h2]

noncomputable def oma421_field (n : Freq) : P :=
  if n = oma421_freq then X 1 ^ 3
  else if n = -oma421_freq then X 2 ^ 3 else 0

lemma oma421_tensor : Tensor 3 oma421_field := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold oma421_field
    split_ifs
    · exact isHomogeneous_X_pow _ _
    · exact isHomogeneous_X_pow _ _
    · exact isHomogeneous_zero _ _ _
  · intro n
    by_cases h : n = oma421_freq
    · subst n
      simp [oma421_field, Ne.symm oma421_freq_ne, conjP]
    by_cases hn : n = -oma421_freq
    · subst n
      simp [oma421_field, Ne.symm oma421_freq_ne, conjP]
    have hn1 : -n ≠ oma421_freq := by
      intro hh
      apply hn
      simpa using congrArg (fun m : Freq => -m) hh
    have hn2 : -n ≠ -oma421_freq := by simpa using h
    simp [oma421_field, h, hn, hn1, hn2, conjP]
  · intro d r
    let W : Freq → ℝ := fun n => (1 + ∑ j, |(n j : ℝ)|)^r
    have hW (m : Freq) : 0 ≤ W m := by
      unfold W
      positivity
    let A := W oma421_freq * ‖coeff d ((X 1 : P) ^ 3)‖
    let B := W (-oma421_freq) * ‖coeff d ((X 2 : P) ^ 3)‖
    have hA : 0 ≤ A := mul_nonneg (hW _) (norm_nonneg _)
    have hB : 0 ≤ B := mul_nonneg (hW _) (norm_nonneg _)
    refine ⟨A + B, ?_⟩
    intro n
    change W n * ‖coeff d (oma421_field n)‖ ≤ A + B
    by_cases h : n = oma421_freq
    · subst n
      simpa [oma421_field, A] using le_add_of_nonneg_right (a := A) hB
    by_cases hn : n = -oma421_freq
    · subst n
      simpa [oma421_field, Ne.symm oma421_freq_ne, B] using le_add_of_nonneg_left (a := B) hA
    simpa [oma421_field, h, hn] using add_nonneg hA hB

lemma oma421_field_lap (n : Freq) : lap (oma421_field n) = 0 := by
  unfold oma421_field
  split_ifs
  · exact oma421_lap1
  · exact oma421_lap2
  · simp [lap]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421224.main) := by
  intro h
  obtain ⟨a, c, _, _, _, hc, hq⟩ := h 3 (by decide) oma421_field oma421_tensor oma421_field_lap
  obtain ⟨q, hq⟩ := hq oma421_freq
  have hd : pderiv 1 (c oma421_freq) = 0 := by
    simpa [oma421_symbol, pderiv_X] using hc oma421_freq 0 1
  let d : Fin 3 →₀ ℕ := Finsupp.single 1 3
  have hds : Finsupp.single (1 : Fin 3) 2 + Finsupp.single 1 1 = d := by
    rw [← Finsupp.single_add]
  have hh := oma421_coeff (c oma421_freq) 1 (Finsupp.single 1 2)
  rw [hd, hds] at hh
  have hcz : coeff d (c oma421_freq) = 0 := by
    norm_num at hh
    exact hh
  have h0 : d 0 = 0 := by simp [d]
  have h2 : d 2 = 0 := by simp [d]
  have hg : coeff d (C Complex.I * symbol oma421_freq * a oma421_freq) = 0 := by
    rw [oma421_symbol, mul_comm (C Complex.I), mul_assoc]
    exact oma421_xmul _ 0 d h0
  have hm : coeff d (metric * q) = 0 := by
    rw [metric, add_mul, coeff_add, pow_two, mul_assoc, mul_comm (X 1) (X 2), mul_assoc,
      oma421_xmul _ 0 d h0, oma421_xmul _ 2 d h2, add_zero]
  have ht : coeff d (oma421_field oma421_freq) = 1 := by
    simpa [oma421_field, d] using oma421_nonzero
  have hhq := congrArg (coeff d) hq
  rw [ht, coeff_add, coeff_add, hg, hm, hcz, add_zero, add_zero] at hhq
  exact one_ne_zero hhq
