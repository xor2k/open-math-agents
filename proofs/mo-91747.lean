import OMAStatements.S_mo_91747
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_91747

theorem dEta_monomial (n : ℕ) (c : E) :
    dEta (monomial n c) = monomial n (derivative c) := by
  unfold dEta
  rw [lsum_apply, sum_monomial_index]
  · rfl
  · simp

theorem dEta_coeff (g : Polynomial E) (n : ℕ) :
    (dEta g).coeff n = derivative (g.coeff n) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, derivative_add]
  | monomial m c =>
    rw [dEta_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

theorem ry0_zero : ry0 0 = 0 := by
  unfold ry0; rw [map_zero, mul_zero, add_zero]

theorem ry0_add (p q : Polynomial E) : ry0 (p + q) = ry0 p + ry0 q := by
  unfold ry0; rw [map_add]; ring

theorem ry0_neg (p : Polynomial E) : ry0 (-p) = -ry0 p := by
  unfold ry0; rw [map_neg]; ring

theorem ry0_inj (g : Polynomial E) (h : ry0 g = 0) : g = 0 := by
  by_contra hg
  have h1 := congrArg (fun p => coeff p (g.natDegree + 1)) h
  simp only [ry0, coeff_add, coeff_X_mul, dEta_coeff, coeff_zero] at h1
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), derivative_zero, add_zero] at h1
  exact hg (leadingCoeff_eq_zero.mp h1)

theorem Ry_coeff (f : D) (n : ℕ) : (Ry f).coeff n = ry0 (f.coeff n) := by
  unfold Ry
  rw [Polynomial.sum_def, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, ry0_zero]

noncomputable def Q0 (g : Polynomial E) : E :=
  g.sum fun b c => ((-(derivative : E →ₗ[B] E)) ^ b) c

theorem Q0_add (p q : Polynomial E) : Q0 (p + q) = Q0 p + Q0 q :=
  sum_add_index p q _ (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)

theorem Q0_monomial (n : ℕ) (c : E) :
    Q0 (monomial n c) = ((-(derivative : E →ₗ[B] E)) ^ n) c :=
  sum_monomial_index c _ (map_zero _)

theorem ry0_monomial (n : ℕ) (c : E) :
    ry0 (monomial n c) = monomial (n + 1) c + monomial n (derivative c) := by
  unfold ry0; rw [dEta_monomial, X_mul_monomial]

theorem pow_succ_ap (n : ℕ) (c : E) :
    ((-(derivative : E →ₗ[B] E)) ^ (n + 1)) c
      = -((-(derivative : E →ₗ[B] E)) ^ n) (derivative c) := by
  rw [pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg]

theorem Q0_ry0 (g : Polynomial E) : Q0 (ry0 g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [ry0_add, Q0_add, hp, hq, add_zero]
  | monomial n c =>
    rw [ry0_monomial, Q0_add, Q0_monomial, Q0_monomial, pow_succ_ap, neg_add_cancel]

theorem decomp (g : Polynomial E) : ∃ h, g = C (Q0 g) + ry0 h := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [Q0_add, ry0_add, C_add]
    linear_combination ha + hb
  | monomial n c =>
    induction n generalizing c with
    | zero => exact ⟨0, by rw [ry0_zero, Q0_monomial, add_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih (derivative c)
      refine ⟨monomial n c + -h, ?_⟩
      rw [Q0_monomial] at hh ⊢
      rw [pow_succ_ap, ry0_add, ry0_neg, ry0_monomial, C_neg]
      linear_combination -hh

theorem Ry_X (f : D) : Ry (X * f) = X * Ry f := by
  ext1 n
  rw [Ry_coeff]
  cases n with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, ry0_zero]
  | succ n => rw [coeff_X_mul, coeff_X_mul, Ry_coeff]

theorem ry0_C (a : E) (g : Polynomial E) :
    ry0 (C a * g) = C a * ry0 g + C (derivative a) * g := by
  ext1 n
  unfold ry0
  have : X * (C a * g) = C a * (X * g) := by ring
  rw [this, mul_add]
  simp only [coeff_add, coeff_C_mul, dEta_coeff, derivative_mul]
  ring

theorem ry0_X (g : Polynomial E) : ry0 (X * g) = X * ry0 g := by
  unfold ry0
  rw [mul_add]
  congr 1
  ext1 n
  rw [dEta_coeff]
  cases n with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, derivative_zero]
  | succ n => rw [coeff_X_mul, coeff_X_mul, dEta_coeff]

end OMA_Helpers

open Polynomial OMA.S_mo_91747 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_91747.main := by
  refine ⟨?_, Ry_X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    ext1 n
    unfold Reta
    rw [coeff_sub, Ry_coeff, coeff_C_mul, coeff_C_mul, Ry_coeff, ry0_C, derivative_X, C_1]
    ring
  · intro f
    ext1 n
    rw [Ry_coeff, coeff_C_mul, coeff_C_mul, Ry_coeff, ry0_X]
  · intro f
    ext1 n
    rw [Ry_coeff, coeff_C_mul, coeff_C_mul, Ry_coeff, ry0_C, derivative_C, C_0, zero_mul, add_zero]
  · intro P P' h
    have h1 : X * P = X * P' := congrArg Prod.fst h
    ext1 n
    rw [← coeff_X_mul P n, h1, coeff_X_mul]
  · intro A K
    constructor
    · intro h
      have h0 : A.coeff 0 = 0 := by
        apply ry0_inj
        have := congrArg (fun p => coeff p 0) h
        simp only [Rx, coeff_add, coeff_X_mul_zero, coeff_zero, add_zero, Ry_coeff] at this
        exact this
      have hA : A = X * divX A := by
        have := X_mul_divX_add A
        rw [h0, C_0, add_zero] at this
        exact this.symm
      refine ⟨divX A, hA, ?_⟩
      rw [hA, Ry_X] at h
      ext1 n
      have := congrArg (fun p => coeff p (n + 1)) h
      simp only [Rx, coeff_add, coeff_X_mul, coeff_zero] at this
      rw [coeff_neg]
      exact eq_neg_of_add_eq_zero_right this
    · rintro ⟨P, rfl, rfl⟩
      unfold Rx
      rw [Ry_X]
      ring
  · intro f
    constructor
    · intro h
      obtain ⟨g, hg⟩ := decomp (f.coeff 0)
      have h' : Q0 (f.coeff 0) = 0 := h
      rw [h', C_0, zero_add] at hg
      refine ⟨C g, divX f, ?_⟩
      have h2 : Ry (C g) = C (f.coeff 0) := by
        ext1 n
        rw [Ry_coeff, coeff_C, coeff_C]
        split_ifs
        · exact hg.symm
        · exact ry0_zero
      rw [h2, add_comm]
      exact (X_mul_divX_add f).symm
    · rintro ⟨A, K, rfl⟩
      change Q0 ((Ry A + X * K).coeff 0) = 0
      rw [coeff_add, coeff_X_mul_zero, add_zero, Ry_coeff, Q0_ry0]
  · intro e
    refine ⟨C (C e), ?_⟩
    change Q0 ((C (C e) : D).coeff 0) = e
    rw [coeff_C_zero, ← monomial_zero_left, Q0_monomial]
    rfl
