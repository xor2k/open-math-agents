import OMAStatements.S_mo_426925
import Mathlib

namespace OMA.P426925
open OMA.S_mo_426925 MvPolynomial

theorem lift_pow {S : Type} [CommRing S] {a b : S} {c : ℕ} (hc : 1 ≤ c) (h : (2 : S) ^ c ∣ a - b)
    (n : ℕ) : (2 : S) ^ (c + n) ∣ a ^ 2 ^ n - b ^ 2 ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h2 : (2 : S) ∣ a ^ 2 ^ n + b ^ 2 ^ n := by
      have h3 : (2 : S) ∣ a ^ 2 ^ n - b ^ 2 ^ n :=
        (dvd_pow_self 2 (by omega : c + n ≠ 0)).trans ih
      have h4 : a ^ 2 ^ n + b ^ 2 ^ n = (a ^ 2 ^ n - b ^ 2 ^ n) + 2 * b ^ 2 ^ n := by ring
      rw [h4]; exact dvd_add h3 (dvd_mul_right _ _)
    have h5 : a ^ 2 ^ (n + 1) - b ^ 2 ^ (n + 1)
        = (a ^ 2 ^ n - b ^ 2 ^ n) * (a ^ 2 ^ n + b ^ 2 ^ n) := by
      rw [pow_succ 2 n, pow_mul, pow_mul]; ring
    rw [h5, ← add_assoc, pow_succ]
    exact mul_dvd_mul ih h2

theorem lift_all {S : Type} [CommRing S] {a b : S} {c s j : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s)
    (h : (2 : S) ^ c ∣ a - b) (hj : 2 ^ j ∣ 2 ^ c * s) : (2 : S) ^ j ∣ a ^ s - b ^ s := by
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : s ≠ 0)
  have h1 : 2 ^ j ∣ 2 ^ (c + n) := by
    have h2 : Nat.Coprime (2 ^ j) m := Nat.Coprime.pow_left j hm.coprime_two_left
    apply h2.dvd_of_dvd_mul_right
    rw [pow_add, mul_assoc]; exact hj
  have h3 : j ≤ c + n := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1
  rw [pow_mul, pow_mul]
  exact ((pow_dvd_pow _ h3).trans (lift_pow hc h n)).trans (sub_dvd_pow_sub_pow _ _ m)

theorem dual_pow (s : ℕ) : ((1 : DualNumber ℤ) + 2 * DualNumber.eps) ^ s
    = 1 + (2 * (s : DualNumber ℤ)) * DualNumber.eps := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have h : (DualNumber.eps : DualNumber ℤ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    push_cast
    linear_combination (4 * (n : DualNumber ℤ)) * h

theorem clause1 (s j : ℕ) (hs : 1 ≤ s) : InvV1 s j ↔ 2 ^ j ∣ 2 * s := by
  constructor
  · intro h
    let f : MvPolynomial (Fin 2) ℤ →+* DualNumber ℤ :=
      eval₂Hom (Int.castRingHom _) ![1, DualNumber.eps]
    obtain ⟨q, hq⟩ := h
    have h1 := congrArg f hq
    have h2 : (1 + 2 * DualNumber.eps : DualNumber ℤ) ^ s - 1 ^ s = 2 ^ j * f q := by
      simpa [f] using h1
    rw [dual_pow, one_pow, add_sub_cancel_left] at h2
    have h3 := congrArg TrivSqZeroExt.snd h2
    have h4 : ((2 : DualNumber ℤ) ^ j) = algebraMap ℤ (DualNumber ℤ) (2 ^ j) := by simp
    have h5 : (2 * (s : DualNumber ℤ)) = algebraMap ℤ (DualNumber ℤ) (2 * s) := by simp
    rw [h4, h5, ← Algebra.smul_def, ← Algebra.smul_def] at h3
    simp only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one] at h3
    have h6 : ((2 ^ j : ℕ) : ℤ) ∣ ((2 * s : ℕ) : ℤ) := ⟨_, by push_cast; exact h3⟩
    exact_mod_cast h6
  · intro h
    refine lift_all (c := 1) le_rfl hs ?_ (by simpa using h)
    exact ⟨X 1, by ring⟩

theorem x_step {S : Type} [CommRing S] (v1 w1 : Sˣ) (v2 t1 t2 : S) (h : (w1 : S) = v1 + 2 * t1) :
    (2 : S) ^ 3 ∣ xel w1 (etaV2 (v1 : S) v2 t1 t2) - xel v1 v2 := by
  have h1 : ((v1⁻¹ : Sˣ) : S) * v1 = 1 := v1.inv_mul
  have h2 : ((w1⁻¹ : Sˣ) : S) * w1 = 1 := w1.inv_mul
  unfold xel
  generalize ((v1⁻¹ : Sˣ) : S) = p at *
  generalize ((w1⁻¹ : Sˣ) : S) = q at *
  generalize (v1 : S) = v at *
  rw [h] at h2 ⊢
  have h3 : q = p - 2 * t1 * p * q := by linear_combination p * h2 - q * h1
  refine ⟨t1 * p * q * etaV2 v v2 t1 t2 - p * (t2 - 3 * v * t1 ^ 2 - 2 * v ^ 2 * t1 - 2 * t1 ^ 3), ?_⟩
  have h4 : 4 * q * etaV2 v v2 t1 t2 = 4 * (p - 2 * t1 * p * q) * etaV2 v v2 t1 t2 := by
    rw [← h3]
  rw [h4]
  unfold etaV2
  linear_combination (-4 * t1 ^ 2 - 4 * v * t1) * h1

theorem val9 (k : ℕ) (hk : 1 ≤ k) : padicValNat 2 (9 ^ k - 1) = 3 + padicValNat 2 k := by
  have h := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (n := 2 * k) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (even_two_mul k)
  have h1 : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
    rw [padicValNat.mul (by norm_num) (by omega)]; simp
  have h2 : padicValNat 2 (3 + 1) = 2 := by
    rw [show 3 + 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have h3 : padicValNat 2 (3 - 1) = 1 := by norm_num
  rw [h1, h2, h3, pow_mul, one_pow] at h
  norm_num at h
  omega

theorem clause2 (k j : ℕ) (hk : 1 ≤ k) : InvX k j ↔ 2 ^ j ∣ 8 * k := by
  constructor
  · intro h
    have hcop : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by norm_num)
    let w : (ZMod (2 ^ j))ˣ := ZMod.unitOfCoprime 3 hcop
    have hw : (w : ZMod (2 ^ j)) = 3 := by simp [w]
    have h1 := h (ZMod (2 ^ j)) 1 w 0 1 6 (by rw [hw]; norm_num)
    have h0 : (2 : ZMod (2 ^ j)) ^ j = 0 := by
      have := ZMod.natCast_self (2 ^ j)
      push_cast at this; exact this
    rw [h0, zero_dvd_iff] at h1
    have h2 : etaV2 (((1 : (ZMod (2 ^ j))ˣ)) : ZMod (2 ^ j)) 0 1 6 = 0 := by
      unfold etaV2; push_cast; ring
    rw [h2] at h1
    have h3 : ((9 ^ k - 1 : ℕ) : ZMod (2 ^ j)) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast
      simp only [xel, hw] at h1
      simp only [Units.val_one, one_pow, mul_zero, sub_zero] at h1
      rw [← h1]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3
    have hne : 9 ^ k - 1 ≠ 0 := by
      have : 9 ^ 1 ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have h4 := (padicValNat_dvd_iff_le (p := 2) hne).mp h3
    rw [val9 k hk] at h4
    refine (padicValNat_dvd_iff_le (p := 2) (by omega)).mpr ?_
    rw [padicValNat.mul (by norm_num) (by omega), show 8 = 2 ^ 3 by norm_num,
      padicValNat.prime_pow]
    exact h4
  · intro h S _ v1 w1 v2 t1 t2 hw
    exact lift_all (c := 3) (by norm_num) hk (x_step v1 w1 v2 t1 t2 hw) (by simpa using h)

theorem clause3 (i : Fin 7) (j : ℕ) : InvX (i + 1) j ↔ j ≤ ![3, 4, 3, 5, 3, 4, 3] i := by
  rw [clause2 _ _ (by omega)]
  by_cases hj : j < 7
  · revert i
    interval_cases j <;> decide
  · have h1 : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor
    · intro h
      have := Nat.le_of_dvd (by omega) h
      have := i.isLt
      omega
    · intro h
      exfalso
      have : ∀ i : Fin 7, ![3, 4, 3, 5, 3, 4, 3] i ≤ 5 := by decide
      have := this i
      omega

abbrev P4 : Type := MvPolynomial (Fin 4) (ZMod 2)

theorem two_zero : (2 : P4) = 0 := CharP.cast_eq_zero P4 2

theorem eta_mod : etaV2 (X 0) (X 1) (X 2) (X 3) = (X 1 + X 0 * (X 2 ^ 2 + X 0 * X 2) : P4) := by
  unfold etaV2
  linear_combination (-3 * X 0 * X 2 ^ 2 - 2 * X 0 ^ 2 * X 2 + X 3 - 2 * X 2 ^ 3) * two_zero

theorem clause4 (s j : ℕ) (hs : 1 ≤ s) : InvV2 s j ↔ j ≤ 2 ^ padicValNat 2 s := by
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : s ≠ 0)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hv : padicValNat 2 (2 ^ n * m) = n := by
    rw [padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rw [hv, InvV2, eta_mod, pow_mul, pow_mul, add_pow_char_pow]
  rw [mul_pow]
  set V : P4 := X 1 ^ 2 ^ n with hV
  set c : P4 := (X 2 ^ 2 + X 0 * X 2) ^ 2 ^ n with hc
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := Polynomial.powAddExpansion V (X 0 ^ 2 ^ n * c) m
    rw [hr] at h
    have h1 := (pow_dvd_pow (X 0 : P4) (Nat.succ_le_of_lt hlt)).trans h
    have h2 : V ^ m + (m : P4) * V ^ (m - 1) * (X 0 ^ 2 ^ n * c) + r * (X 0 ^ 2 ^ n * c) ^ 2 - V ^ m
        = X 0 ^ 2 ^ n * (c * ((m : P4) * V ^ (m - 1) + r * (X 0 ^ 2 ^ n * c))) := by ring
    rw [h2, Nat.succ_eq_add_one, pow_succ] at h1
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R := ZMod 2) (0 : Fin 4)))).mp h1
    obtain ⟨q, hq⟩ := h3
    have h4 := congrArg (eval (![0, 1, 1, 0] : Fin 4 → ZMod 2)) hq
    have h5 : ((m : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hm
    have h6 : (2 : ℕ) ^ n ≠ 0 := by positivity
    simp [hV, hc, h5, h6] at h4
  · intro h
    refine (pow_dvd_pow (X 0 : P4) h).trans ?_
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ m)
    exact ⟨c, by ring⟩

theorem clause5 : {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ InvV2 p.1 p.2 ∧ 6 * p.1 ≤ 2 * p.2 + 2 + 30} =
      {(1, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 2), (4, 3), (4, 4), (5, 1), (6, 2), (8, 8)} := by
  have v1 : padicValNat 2 1 = 0 := by simp
  have v2 : padicValNat 2 2 = 1 := by simp
  have v3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have v4 : padicValNat 2 4 = 2 := by
    rw [show 4 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have v5 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have v6 : padicValNat 2 6 = 1 := by
    rw [show 6 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num), v2, v3]
  have v7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have v8 : padicValNat 2 8 = 3 := by
    rw [show 8 = 2 ^ 3 by norm_num, padicValNat.prime_pow]
  ext ⟨s, j⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hj, h, hst⟩
    rw [clause4 s j hs] at h
    have h1 : 2 ^ padicValNat 2 s ≤ s := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : s ≤ 8 := by omega
    interval_cases s <;> simp only [v1, v2, v3, v4, v5, v6, v7, v8] at h <;> omega
  · intro h
    have key : 1 ≤ s ∧ 1 ≤ j ∧ j ≤ 2 ^ padicValNat 2 s ∧ 6 * s ≤ 2 * j + 2 + 30 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [v1, v2, v3, v4, v5, v6, v8] <;> norm_num
    exact ⟨key.1, key.2.1, (clause4 s j key.1).mpr key.2.2.1, key.2.2.2⟩

end OMA.P426925

open OMA.P426925 in
theorem OMA.solution : type_of% @OMA.S_mo_426925.main :=
  ⟨clause1, clause2, clause3, clause4, clause5⟩
