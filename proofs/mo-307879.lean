import OMAStatements.S_mo_307879
import Mathlib

namespace OMA_Helpers
open Finset OMA.S_mo_307879

theorem pow_split {R : Type*} [CommRing R] (u v : R) (n : ℕ) (hn : 0 < n) :
    (u + v) ^ n - u ^ n - v ^ n = ∑ l ∈ Ico 1 n, (n.choose l : R) * (u ^ l * v ^ (n - l)) := by
  rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, zero_add]
  rw [Finset.sum_congr rfl (fun l _ => mul_comm (u ^ l * v ^ (n - l)) (n.choose l : R))]
  push_cast
  ring

noncomputable def beta {R : Type*} [CommRing R] (p : ℕ) (u v : R) : R :=
  ∑ l ∈ Ico 1 p, ((p.choose l / p : ℕ) : R) * (u ^ l * v ^ (p - l))

theorem p_beta {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (u v : R) :
    (p : R) * beta p u v = (u + v) ^ p - u ^ p - v ^ p := by
  rw [pow_split u v p hp.pos, beta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hl.2)]

theorem map_beta {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (u v : R) :
    f (beta p u v) = beta p (f u) (f v) := by
  simp [beta, map_sum]

theorem beta_cocycle {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (u v w : R) :
    beta p v w - beta p (u + v) w + beta p u (v + w) - beta p u v = 0 := by
  have key : beta p (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 2)
      - beta p (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2)
      + beta p (MvPolynomial.X 0) (MvPolynomial.X 1 + MvPolynomial.X 2)
      - beta p (MvPolynomial.X 0) (MvPolynomial.X 1) = 0 := by
    have h0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply (mul_eq_zero.mp _).resolve_left h0
    rw [mul_sub, mul_add, mul_sub]
    simp only [p_beta p hp]
    ring
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![u, v, w]) key
  simp only [map_sub, map_add, map_beta, map_zero, MvPolynomial.eval₂Hom_X'] at this
  simpa using this

theorem b_eq (p i : ℕ) : b p i = beta p (MvPolynomial.X 0 ^ p ^ i) (MvPolynomial.X 1 ^ p ^ i) := by
  unfold b beta tensor
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_pow, Polynomial.aeval_X, ← pow_mul, mul_comm]

theorem B_eq (p i : ℕ) : B p i = beta p (MvPolynomial.X 0 ^ p ^ i) (MvPolynomial.X 1 ^ p ^ i) := rfl

theorem fact_inv (p j l : ℕ) [Fact p.Prime] (hj : j < p) (hl : l ≤ j) :
    ((j.factorial : ZMod p)⁻¹) * (j.choose l : ZMod p)
      = ((l.factorial : ZMod p)⁻¹) * (((j - l).factorial : ZMod p)⁻¹) := by
  have hf : ∀ k, k < p → (k.factorial : ZMod p) ≠ 0 := fun k hk h => by
    rw [ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial] at h
    omega
  have h1 := hf j hj
  have h2 := hf l (by omega)
  have h3 := hf (j - l) (by omega)
  have h4 : (j.choose l : ZMod p) * l.factorial * (j - l).factorial = j.factorial := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hl)
  field_simp
  linear_combination h4

theorem fact_inv_p (p l : ℕ) [Fact p.Prime] (h1 : 1 ≤ l) (hl : l < p) :
    ((l.factorial : ZMod p)⁻¹) * (((p - l).factorial : ZMod p)⁻¹)
      = - ((p.choose l / p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hf : ∀ k, k < p → (k.factorial : ZMod p) ≠ 0 := fun k hk h => by
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_factorial] at h
    omega
  have h2 := hf l (by omega)
  have h3 := hf (p - l) (by omega)
  have h4 : (p.choose l / p) * l.factorial * (p - l).factorial = (p - 1).factorial := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_factorial_pred hp.ne_zero, ← Nat.choose_mul_factorial_mul_factorial hl.le,
      ← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hl)]
  have h5 : ((p.choose l / p : ℕ) : ZMod p) * l.factorial * (p - l).factorial = -1 := by
    rw [← ZMod.wilsons_lemma p]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) h4
  field_simp
  linear_combination h5

theorem tensor_a (p i l m : ℕ) : tensor (a p i l) (a p i m) =
    MvPolynomial.C ((l.factorial : ZMod p)⁻¹ * (m.factorial : ZMod p)⁻¹) *
      ((MvPolynomial.X 0 ^ p ^ i) ^ l * (MvPolynomial.X 1 ^ p ^ i) ^ m) := by
  simp only [tensor, a, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← pow_mul,
    MvPolynomial.algebraMap_eq, mul_comm (p ^ i)]
  ring

theorem frob (p i : ℕ) [Fact p.Prime] {σ : Type*} (x y : MvPolynomial σ (ZMod p)) :
    (x + y) ^ p ^ i = x ^ p ^ i + y ^ p ^ i := add_pow_char_pow x y p i

theorem cop_a (p i j : ℕ) [Fact p.Prime] (h0 : 0 < j) (hj : j < p) :
    cop (a p i j) = ∑ l ∈ Ico 1 j, tensor (a p i l) (a p i (j - l)) := by
  have e : cop (a p i j) = MvPolynomial.C ((j.factorial : ZMod p)⁻¹) *
      ((MvPolynomial.X 0 ^ p ^ i + MvPolynomial.X 1 ^ p ^ i) ^ j - (MvPolynomial.X 0 ^ p ^ i) ^ j
        - (MvPolynomial.X 1 ^ p ^ i) ^ j) := by
    rw [← frob]
    simp only [cop, a, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← pow_mul,
      MvPolynomial.algebraMap_eq, mul_comm (p ^ i)]
    ring
  rw [e, pow_split _ _ _ h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  rw [tensor_a, ← fact_inv p j l hj hl.2.le, ← mul_assoc, map_mul, map_natCast]

theorem coeff_XX (p c d r s : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 r + Finsupp.single 1 s)
      ((MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d : MvPolynomial (Fin 2) (ZMod p)))
      = if c = r ∧ d = s then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    MvPolynomial.coeff_monomial, mul_one]
  congr 1
  apply propext
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem coeff_cop (p r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hd : p ∣ (r + s).choose r)
    (f : Polynomial (ZMod p)) :
    MvPolynomial.coeff (Finsupp.single 0 r + Finsupp.single 1 s) (cop f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    have : cop (f + g) = cop f + cop g := by simp only [cop, map_add]; ring
    rw [this, MvPolynomial.coeff_add, hf, hg, add_zero]
  | monomial n c =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : cop (Polynomial.monomial 0 c) = MvPolynomial.C (-c) := by
        simp [cop, MvPolynomial.algebraMap_eq]
      rw [this, MvPolynomial.coeff_C, if_neg]
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
      omega
    · have : cop (Polynomial.monomial n c) = MvPolynomial.C c *
          ∑ l ∈ Ico 1 n, MvPolynomial.C (n.choose l : ZMod p) *
            (MvPolynomial.X 0 ^ l * MvPolynomial.X 1 ^ (n - l)) := by
        simp only [map_natCast]
        rw [← pow_split _ _ _ hn]
        simp only [cop, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        ring
      rw [this, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero, mul_zero]
      intro l hl
      rw [Finset.mem_Ico] at hl
      rw [MvPolynomial.coeff_C_mul, coeff_XX]
      split_ifs with h
      · obtain ⟨rfl, h⟩ := h
        have : n = l + s := by omega
        rw [this, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
      · rw [mul_zero]

theorem not_cob (p i : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) : cop f ≠ b p i := by
  intro h
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ i := pow_pos hp.pos i
  have h2 := hp.two_le
  have hs : p ^ i + (p - 1) * p ^ i = p ^ (i + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h1 := coeff_cop p (p ^ i) ((p - 1) * p ^ i) hq (Nat.mul_pos (by omega) hq) (by
    rw [hs]
    exact hp.dvd_choose_pow hq.ne' (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)).ne) f
  rw [h, b, MvPolynomial.coeff_sum, Finset.sum_eq_single 1] at h1
  · rw [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul, tensor] at h1
    simp only [map_pow, Polynomial.aeval_X] at h1
    rw [coeff_XX] at h1
    simp [Nat.div_self hp.pos] at h1
  · intro l _ hl
    rw [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul, tensor]
    simp only [map_pow, Polynomial.aeval_X]
    rw [coeff_XX, if_neg, mul_zero]
    rintro ⟨h, -⟩
    exact hl (Nat.eq_of_mul_eq_mul_right hq (by rw [h, one_mul]))
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩) h

theorem a_one (p i : ℕ) : a p i 1 = h p i := by
  by_cases hp : p = 1
  · subst hp
    exact Subsingleton.elim _ _
  · simp [a, h]

end OMA_Helpers

open Finset OMA.S_mo_307879 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_307879.main := by
  intro p _ i
  have hp : p.Prime := Fact.out
  refine ⟨?_, a_one p i, fun j h0 hj => cop_a p i j h0 hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cop, h, map_pow, Polynomial.aeval_X, frob]
    ring
  · rw [b_eq, beta, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [tensor_a, fact_inv_p p l hl.1 hl.2, map_neg, map_natCast, neg_mul]
  · rw [b_eq, diff2]
    simp only [← AlgHom.coe_toRingHom, map_beta]
    simp only [AlgHom.coe_toRingHom, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, frob]
    exact beta_cocycle p hp _ _ _
  · rintro ⟨f, hf⟩
    exact not_cob p i f hf
  · rw [B_eq, p_beta p hp]
  · rw [B_eq, b_eq, map_beta]
    simp only [map_pow, MvPolynomial.map_X]
  · rintro rfl
    simp [b, h]
  · intro h2
    have := hp.two_le
    refine ⟨a p i 2, ?_⟩
    rw [cop_a p i 2 (by omega) (by omega)]
    simp [a_one]
