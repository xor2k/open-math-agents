import OMAReductions.R_oeis_a309580_R1
import Mathlib

/-!
For odd primes where two is a square, the eigenvalues are `1 + r` and
`1 - r`, with product `-1`. A scalar power has equal powers of these
eigenvalues, and a nonidentity scalar occurs precisely when the order
of `1 + r` is divisible by four. When two is a nonsquare, Frobenius
sends the recurrence matrix to its conjugate and their product is `-1`.
-/

namespace PellPrimeClassification

private abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

private def recurrence (p : ℕ) : Mat p := !![0, 1; 1, 2]

private def onlyIdentityScalar (p : ℕ) : Prop :=
  ∀ (k : ℕ) (t : ZMod p), recurrence p ^ k = t • 1 → t = 1

private theorem recurrence_order_pos {p : ℕ} [Fact p.Prime] :
    0 < orderOf (recurrence p) := by
  obtain ⟨U, hU⟩ : IsUnit (recurrence p) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [recurrence, Matrix.det_fin_two])
  rw [← hU, orderOf_units]
  exact (isOfFinOrder_of_finite U).orderOf_pos

private theorem onlyIdentityScalar_iff {p : ℕ} [Fact p.Prime] :
    (∀ k : ℕ, k < orderOf (recurrence p) →
      (∃ t : ZMod p, recurrence p ^ k = t • 1) → k = 0) ↔ onlyIdentityScalar p := by
  constructor
  · intro h k t ht
    have he : recurrence p ^ (k % orderOf (recurrence p)) = t • 1 :=
      (pow_mod_orderOf _ _).trans ht
    have hk := h _ (Nat.mod_lt _ recurrence_order_pos) ⟨t, he⟩
    rw [hk, pow_zero] at he
    have h00 := congrArg (fun A : Mat p => A 0 0) he
    simpa [Matrix.smul_apply] using h00.symm
  · rintro h k hk ⟨t, ht⟩
    have he : recurrence p ^ k = 1 := by simpa [h k t ht] using ht
    by_contra hn
    exact pow_ne_one_of_lt_orderOf hn hk he

private theorem two_onlyIdentityScalar : onlyIdentityScalar 2 := by
  have hsq : recurrence 2 ^ 2 = 1 := by decide
  intro k t ht
  have he : recurrence 2 ^ (k % 2) = t • 1 :=
    (pow_eq_pow_of_modEq (Nat.mod_modEq k 2) hsq).trans ht
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with h | h
  · rw [h, pow_zero] at he
    simpa [Matrix.smul_apply] using (congrArg (fun A : Mat 2 => A 0 0) he).symm
  · rw [h, pow_one] at he
    have hz : (1 : ZMod 2) = 0 := by
      simpa [recurrence, Matrix.smul_apply, Matrix.one_apply] using
        congrArg (fun A : Mat 2 => A 0 1) he
    exact (one_ne_zero hz).elim

private theorem nonsquare_not_onlyIdentityScalar {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (hn : ¬ IsSquare (2 : ZMod p)) : ¬ onlyIdentityScalar p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
  have hEuler : (2 : ZMod p) ^ (p / 2) = -1 := by
    have h := (quadraticChar_eq_pow_of_char_ne_two' hchar (2 : ZMod p)).symm
    rw [ZMod.card, quadraticChar_neg_one_iff_not_isSquare.mpr hn, Int.cast_neg, Int.cast_one] at h
    exact h
  let S : Mat p := !![-1, 1; 1, 1]
  let C : ZMod p →+* Mat p := Matrix.scalar (Fin 2)
  have hM : recurrence p = 1 + S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [recurrence, S]
    ring
  have hS : S ^ 2 = C 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, C, Matrix.scalar_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hpOdd := (Fact.out : p.Prime).odd_of_ne_two hp₂
  have hpExp : 2 * (p / 2) + 1 = p := by
    obtain ⟨j, hj⟩ := hpOdd
    omega
  have hSp : S ^ p = -S := by
    calc
      S ^ p = (S ^ 2) ^ (p / 2) * S := by rw [← pow_mul, ← pow_succ, hpExp]
      _ = -S := by rw [hS, ← map_pow, hEuler, map_neg, map_one, neg_one_mul]
  have hMp : recurrence p ^ p = 1 - S := by
    rw [hM, add_pow_char_of_commute p (Commute.one_left S), hSp, one_pow, sub_eq_add_neg]
  have hscalar : recurrence p ^ (p + 1) = (-1 : ZMod p) • 1 := by
    calc
      recurrence p ^ (p + 1) = (1 - S) * (1 + S) := by rw [pow_succ, hMp, hM]
      _ = 1 - S ^ 2 := by noncomm_ring
      _ = C (-1) := by
        rw [hS, ← C.map_one, ← C.map_sub]
        congr 1
        ring
      _ = (-1 : ZMod p) • 1 := by
        simp only [C, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  intro h
  exact Ring.neg_one_ne_one_of_char_ne_two hchar (h _ _ hscalar)

private theorem split_scalar_iff {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ^ 2 = 2 * a + 1) (hb : b ^ 2 = 2 * b + 1) (hne : a ≠ b)
    (k : ℕ) (t : ZMod p) :
    recurrence p ^ k = t • 1 ↔ a ^ k = t ∧ b ^ k = t := by
  have coefficients (n : ℕ) : ∃ x y : ZMod p,
      recurrence p ^ n = !![x, y; y, x + 2 * y] ∧
      a ^ n = x + y * a ∧ b ^ n = x + y * b := by
    induction n with
    | zero =>
      refine ⟨1, 0, ?_, by simp, by simp⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      obtain ⟨x, y, hM, h₁, h₂⟩ := ih
      refine ⟨y, x + 2 * y, ?_, ?_, ?_⟩
      · rw [pow_succ, hM]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [recurrence, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · rw [pow_succ, h₁]
        linear_combination y * ha
      · rw [pow_succ, h₂]
        linear_combination y * hb
  obtain ⟨x, y, hM, h₁, h₂⟩ := coefficients k
  rw [hM]
  constructor
  · intro h
    have hy : y = 0 := by
      simpa [Matrix.smul_apply, Matrix.one_apply] using congrArg (fun A : Mat p => A 0 1) h
    have hx : x = t := by
      simpa [Matrix.smul_apply] using congrArg (fun A : Mat p => A 0 0) h
    simp [h₁, h₂, hy, hx]
  · rintro ⟨hat, hbt⟩
    have hprod : y * (a - b) = 0 := by linear_combination -h₁ + h₂ + hat - hbt
    have hy := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
    have hx : x = t := by simpa [h₁, hy] using hat
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy, Matrix.smul_apply]

private theorem four_dvd_order_of_pow_sq_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hneg : (-1 : ZMod p) ≠ 1) {a : ZMod p} {j : ℕ} (h : (a ^ j) ^ 2 = -1) :
    4 ∣ orderOf a := by
  have h₄ : (a ^ j) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]
    norm_num
  have hord : orderOf (a ^ j) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa [h] using hneg) (by simpa using h₄)
  rw [← hord]
  exact orderOf_pow_dvd j

private theorem split_onlyIdentityScalar_iff {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    {r : ZMod p} (hr : r ^ 2 = 2) :
    onlyIdentityScalar p ↔ ¬ 4 ∣ orderOf (1 + r) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
  have hneg : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  let a := 1 + r
  let b := 1 - r
  have ha : a ^ 2 = 2 * a + 1 := by
    dsimp [a]
    linear_combination hr
  have hb : b ^ 2 = 2 * b + 1 := by
    dsimp [b]
    linear_combination hr
  have hne : a ≠ b := by
    intro he
    have hprod : (2 : ZMod p) * r = 0 := by
      dsimp [a, b] at he
      linear_combination he
    have hz := (mul_eq_zero.mp hprod).resolve_left (Ring.two_ne_zero hchar)
    exact Ring.two_ne_zero hchar (by simpa [hz] using hr.symm)
  have hab : a * b = -1 := by
    dsimp [a, b]
    linear_combination -hr
  have scalar (k : ℕ) (t : ZMod p) := split_scalar_iff ha hb hne k t
  change onlyIdentityScalar p ↔ ¬ 4 ∣ orderOf a
  constructor
  · intro h hd
    obtain ⟨m, hm⟩ := hd
    have ha₀ : a ≠ 0 := by
      intro hz
      simp [hz] at hab
    have hpos : 0 < orderOf a :=
      Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one ha₀)
        (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    have hmpos : 0 < m := by omega
    have hsq : (a ^ (2 * m)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * m * 2 = orderOf a by omega, pow_orderOf_eq_one]
    have haneg : a ^ (2 * m) = -1 :=
      (sq_eq_one_iff.mp hsq).resolve_left (pow_ne_one_of_lt_orderOf (by omega) (by omega))
    have hbneg : b ^ (2 * m) = -1 := by
      have hpow := congrArg (fun x : ZMod p => x ^ (2 * m)) hab
      rw [mul_pow, haneg, (even_two_mul m).neg_one_pow] at hpow
      simpa using congrArg (fun x : ZMod p => -x) hpow
    exact hneg (h _ _ ((scalar _ _).mpr ⟨haneg, hbneg⟩))
  · intro h k t ht
    obtain ⟨hat, hbt⟩ := (scalar k t).mp ht
    have hsq : t ^ 2 = (-1 : ZMod p) ^ k := by
      rw [← hab, mul_pow, hat, hbt, pow_two]
    rcases Nat.even_or_odd k with he | ho
    · rcases sq_eq_one_iff.mp (hsq.trans he.neg_one_pow) with ht₁ | ht₁
      · exact ht₁
      · obtain ⟨j, hj⟩ := he
        have hpow : (a ^ j) ^ 2 = -1 := by
          rw [← pow_mul, show j * 2 = k by omega, hat, ht₁]
        exact (h (four_dvd_order_of_pow_sq_eq_neg_one hneg hpow)).elim
    · have hpow : (a ^ k) ^ 2 = -1 := by rw [hat, hsq, ho.neg_one_pow]
      exact (h (four_dvd_order_of_pow_sq_eq_neg_one hneg hpow)).elim

end PellPrimeClassification

open PellPrimeClassification in
theorem OMA.solution : OMA.R_oeis_a309580_R1.H1 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  change (∀ k : ℕ, k < orderOf (recurrence p) →
    (∃ t : ZMod p, recurrence p ^ k = t • 1) → k = 0) ↔ _
  rw [onlyIdentityScalar_iff]
  by_cases hp₂ : p = 2
  · subst p
    simp [two_onlyIdentityScalar]
  · rw [or_iff_right hp₂]
    have hs := ZMod.exists_sq_eq_two_iff hp₂
    rcases em (p % 8 = 7) with h₇ | h₇
    · obtain ⟨r, hr⟩ := (hs.mpr (Or.inr h₇)).exists_sq
      have hab : (1 + r) * (1 - r) = (-1 : ZMod p) := by linear_combination hr
      have ha : (1 + r : ZMod p) ≠ 0 := by
        intro hz
        simp [hz] at hab
      have hd : ¬ 4 ∣ orderOf (1 + r) := by
        intro h
        have hd := h.trans (ZMod.orderOf_dvd_card_sub_one ha)
        omega
      simpa [h₇] using (split_onlyIdentityScalar_iff hp₂ hr.symm).mpr hd
    · rw [or_iff_right h₇]
      by_cases h₁ : p % 8 = 1
      · obtain ⟨r, hr⟩ := (hs.mpr (Or.inl h₁)).exists_sq
        simp only [h₁, true_and]
        constructor
        · intro h
          exact ⟨r, hr.symm, (split_onlyIdentityScalar_iff hp₂ hr.symm).mp h⟩
        · rintro ⟨s, hs', hd⟩
          exact (split_onlyIdentityScalar_iff hp₂ hs').mpr hd
      · simp only [h₁, false_and, iff_false]
        exact nonsquare_not_onlyIdentityScalar hp₂ (fun h => (hs.mp h).elim h₁ h₇)
