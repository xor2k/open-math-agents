import OMAStatements.S_mo_368982

open OMA.S_mo_368982
open MvPolynomial Finsupp

lemma OMA.mo368982_coeff_pderiv (i : Fin 3) (p : MvPolynomial (Fin 3) ℝ)
    (m : Fin 3 →₀ ℕ) :
    coeff m (pderiv i p) = coeff (m + single i 1) p * ((m i : ℝ) + 1) := by
  first
  | simpa only [Nat.cast_add, Nat.cast_one] using MvPolynomial.coeff_pderiv (i := i) p m
  | classical
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
        simp [hp, hq, add_mul]
    | monomial n a =>
        rw [pderiv_monomial, coeff_monomial, coeff_monomial]
        by_cases h : n = m + single i 1
        · simp [h, Nat.cast_add]
        · by_cases hn : n i = 0
          · simp [h, hn]
          · have hle : single i 1 ≤ n :=
              Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hn)
            have hsub : n - single i 1 ≠ m := fun e =>
              h ((tsub_eq_iff_eq_add_of_le hle).mp e)
            simp [h, hsub]

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    simpa [OMA.mo368982_coeff_pderiv, Nat.cast_add, Nat.cast_one] using
      congrArg (fun f : MvPolynomial (Fin 3) ℝ => coeff m f) h
  · intro h
    apply MvPolynomial.ext
    intro m
    simpa [OMA.mo368982_coeff_pderiv, Nat.cast_add, Nat.cast_one] using h m
