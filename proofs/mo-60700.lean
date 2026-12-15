import OMAStatements.S_mo_60700
import Mathlib

open OMA.S_mo_60700

namespace Polar

set_option maxHeartbeats 800000 in
private lemma lengths (n a b c d : ℕ) (h : a+b+c+d = n) :
    (↑(min (a+b) (n-(a+b)) : ℕ) : ℤ) + (↑(min (a+c) (n-(a+c)) : ℕ) : ℤ) +
      (↑(min (a+d) (n-(a+d)) : ℕ) : ℤ) -
      (↑(min a (n-a) : ℕ) : ℤ) - (↑(min b (n-b) : ℕ) : ℤ) -
      (↑(min c (n-c) : ℕ) : ℤ) - (↑(min d (n-d) : ℕ) : ℤ) =
      ↑(min (2 * min4 a b c d) (n - 2 * max4 a b c d)) := by
  rw [show n-(a+b) = c+d by omega, show n-(a+c) = b+d by omega,
    show n-(a+d) = b+c by omega]
  by_cases ha : n ≤ 2*a
  · have z : n - 2*max4 a b c d = 0 := by unfold max4; omega
    rw [z, Nat.min_zero]
    omega
  by_cases hb : n ≤ 2*b
  · have z : n - 2*max4 a b c d = 0 := by unfold max4; omega
    rw [z, Nat.min_zero]
    omega
  by_cases hc : n ≤ 2*c
  · have z : n - 2*max4 a b c d = 0 := by unfold max4; omega
    rw [z, Nat.min_zero]
    omega
  by_cases hd : n ≤ 2*d
  · have z : n - 2*max4 a b c d = 0 := by unfold max4; omega
    rw [z, Nat.min_zero]
    omega
  rw [min_eq_left (show a ≤ n-a by omega), min_eq_left (show b ≤ n-b by omega),
    min_eq_left (show c ≤ n-c by omega), min_eq_left (show d ≤ n-d by omega)]
  unfold min4 max4
  by_cases x : a+b ≤ c+d <;> by_cases y : a+c ≤ b+d <;>
    by_cases w : a+d ≤ b+c <;> omega

private lemma uniqueDiv (n : ℕ) (hn : 4 ≤ n) (D : SymDivisor n)
    (hz : ∀ a b c d, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a+b+c+d = n →
      fCurveInt n D a b c d = 0) : ∀ k, k ≤ n → D.coeff k = 0 := by
  have step (k : ℕ) (hk : k+2 ≤ n) :
      D.coeff (k+1) - D.coeff k = (k : ℤ) * D.coeff 2 := by
    induction k with
    | zero => simp [D.coeff_one, D.coeff_zero]
    | succ k ih =>
      by_cases h0 : k = 0
      · subst k
        simp [D.coeff_one]
      have e := hz 1 1 k (n-(k+2)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      unfold fCurveInt at e
      rw [D.coeff_one, show 1+1 = 2 by rfl, show 1+k = k+1 by omega,
        show 1+(n-(k+2)) = n-(k+1) by omega,
        D.coeff_symm (k+1) (by omega), D.coeff_symm (k+2) (by omega)] at e
      rw [Nat.cast_succ, add_mul, one_mul]
      specialize ih (by omega)
      change D.coeff (k+2) - D.coeff (k+1) = _
      omega
  have z := step (n-2) (by omega)
  rw [show n-2+1 = n-1 by omega, D.coeff_symm 1 (by omega), D.coeff_one,
    D.coeff_symm 2 (by omega)] at z
  have z2 : D.coeff 2 = 0 := by
    have eq : ((↑(n-2 : ℕ) : ℤ) + 1) * D.coeff 2 = 0 := by
      rw [add_mul, one_mul]
      omega
    exact (mul_eq_zero.mp eq).resolve_left (by omega)
  intro k hk
  by_cases he : k = n
  · exact (congrArg D.coeff he).trans ((D.coeff_symm 0 (by omega)).trans D.coeff_zero)
  induction k with
  | zero => exact D.coeff_zero
  | succ k ih =>
    have e := step k (by omega)
    rw [z2, mul_zero, ih (by omega) (by omega)] at e
    omega

private lemma gitCoeff (n k : ℕ) (hk : k ≤ n) :
    (kapranovGIT n).coeff k =
    ((n : ℤ)-1) * ↑(min k (n-k)) - (k : ℤ) * (n-k) := by
  simp only [kapranovGIT, if_pos hk]
  rcases le_total k (n-k) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h, Nat.cast_sub hk]
    ring

private lemma git (n a b c d : ℕ) (h : a+b+c+d = n) :
    fCurveInt n (kapranovGIT n) a b c d =
      ((n : ℤ)-1) * ↑(min (2 * min4 a b c d) (n - 2 * max4 a b c d)) := by
  unfold fCurveInt
  simp only [gitCoeff n _ (by omega : a+b ≤ n), gitCoeff n _ (by omega : a+c ≤ n),
    gitCoeff n _ (by omega : a+d ≤ n), gitCoeff n a (by omega), gitCoeff n b (by omega),
    gitCoeff n c (by omega), gitCoeff n d (by omega), ← lengths n a b c d h]
  subst n
  push_cast
  ring

private lemma psi (n a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (h : a+b+c+d = n) :
    fCurveInt n (kapranovPsi n) a b c d = ((n : ℤ)-1) * countOnes a b c d := by
  have e (k : ℕ) (hk : 1 ≤ k) (hl : k+2 ≤ n) :
      (kapranovPsi n).coeff k = (k : ℤ) * (n-k) - ((n : ℤ)-1) * (if k = 1 then 1 else 0) := by
    by_cases h1 : k = 1
    · subst k
      simp [SymDivisor.coeff_one]
    · simp [kapranovPsi, show 2 ≤ k by omega, hl, Nat.cast_sub (show k ≤ n by omega), h1]
  unfold fCurveInt countOnes
  simp (disch := omega) only [e, if_neg (show a+b ≠ 1 by omega),
    if_neg (show a+c ≠ 1 by omega), if_neg (show a+d ≠ 1 by omega)]
  subst n
  push_cast
  ring

set_option maxHeartbeats 1000000 in
private lemma chow (n a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (h : a+b+c+d = n) :
    fCurveInt n (kapranovChow n) a b c d = 12 * (a : ℤ) * b * c * d := by
  simp (disch := omega) only [fCurveInt, kapranovChow, if_pos, Nat.cast_sub]
  subst n
  push_cast
  ring

end Polar

open Polar

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_60700.main := by
  have gn (n : ℕ) (hn : 4 ≤ n) : isFNef n (kapranovGIT n) := by
    intro a b c d ha hb hc hd h
    rw [git n a b c d h]
    exact mul_nonneg (by omega) (by positivity)
  have pn (n : ℕ) (hn : 4 ≤ n) : isFNef n (kapranovPsi n) := by
    intro a b c d ha hb hc hd h
    rw [psi n a b c d ha hb hc hd h]
    apply mul_nonneg (by omega)
    unfold countOnes
    split_ifs <;> omega
  have ca (n : ℕ) : isFAmple n (kapranovChow n) := by
    intro a b c d ha hb hc hd h
    rw [chow n a b c d ha hb hc hd h]
    positivity
  refine ⟨uniqueDiv, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, gn n hn, ?_, ?_⟩
    · intro a b c d ha hb hc hd h
      rw [git n a b c d h]
      exact ⟨fun he => by rw [Nat.sub_eq_zero_of_le he, Nat.min_zero, Nat.cast_zero, mul_zero],
        fun _ => rfl⟩
    · intro amp
      by_contra he
      have h : 1+1+1+(n-3) = n := by omega
      have p := amp 1 1 1 (n-3) (by omega) (by omega) (by omega) (by omega) h
      have z : n - 2*max4 1 1 1 (n-3) = 0 := by unfold max4; omega
      rw [git _ _ _ _ _ h, z, Nat.min_zero, Nat.cast_zero, mul_zero] at p
      omega
    · intro he a b c d ha hb hc hd h
      rw [git n a b c d h]
      apply mul_pos (by omega)
      apply Nat.cast_pos.mpr
      apply lt_min
      · unfold min4
        omega
      · unfold max4
        omega
  · intro n hn
    refine ⟨psi n, pn n hn, ?_, ?_⟩
    · intro amp
      by_contra he
      have h : 2+2+2+(n-6) = n := by omega
      have p := amp 2 2 2 (n-6) (by omega) (by omega) (by omega) (by omega) h
      rw [psi n 2 2 2 (n-6) (by omega) (by omega) (by omega) (by omega) h] at p
      simp [countOnes, show n-6 ≠ 1 by omega] at p
    · intro he a b c d ha hb hc hd h
      rw [psi n a b c d ha hb hc hd h]
      apply mul_pos (by omega)
      unfold countOnes
      split_ifs <;> omega
  · intro n hn
    refine ⟨chow n, ?_, ca n⟩
    intro k hk hl
    simp only [kapranovChow, if_pos (show 1 ≤ k ∧ k+1 ≤ n by omega),
      Nat.cast_sub (show k ≤ n by omega)]
    have hk' : (0 : ℤ) < k := by omega
    have hl' : (0 : ℤ) < n - (k : ℤ) := by omega
    apply mul_pos (mul_pos hk' hl')
    rw [show (k : ℤ) * (n-k) - (n-1) = (k-1 : ℤ) * (n-k-1) by ring]
    exact mul_pos (by omega) (by omega)
  · intro n hn x y z hx hy hz a b c d ha hb hc hd h
    have p := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hx (ca n a b c d ha hb hc hd h))
        (mul_nonneg hy (pn n hn a b c d ha hb hc hd h)))
      (mul_nonneg hz (gn n hn a b c d ha hb hc hd h))
    calc
      0 < x * fCurveInt n (kapranovChow n) a b c d +
          y * fCurveInt n (kapranovPsi n) a b c d +
          z * fCurveInt n (kapranovGIT n) a b c d := p
      _ = _ := by
        simp only [fCurveInt, linCombDiv]
        ring
