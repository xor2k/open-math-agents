import OMAStatements.S_mo_379975
import Mathlib

namespace OMA.P_mo_379975

open MvPolynomial Finset

variable {F K : Type*} [Field F] [Field K] (f : F →+* K)

lemma pd_mono {n : ℕ} (x : Fin (n + 1) → K) (k i j : Fin (n + 1)) (m : ℕ) :
    eval₂ f x (pderiv k (X i ^ m * X j : MvPolynomial (Fin (n + 1)) F)) =
      (m : K) * x i ^ (m - 1) * (if i = k then 1 else 0) * x j + x i ^ m * (if j = k then 1 else 0) := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  split_ifs <;> simp <;> ring

lemma pd_pow {n : ℕ} (x : Fin (n + 1) → K) (k i : Fin (n + 1)) (m : ℕ) :
    eval₂ f x (pderiv k (X i ^ m : MvPolynomial (Fin (n + 1)) F)) =
      (m : K) * x i ^ (m - 1) * (if i = k then 1 else 0) := by
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

def y {n : ℕ} (x : Fin (n + 1) → K) (j : ℕ) : K := if h : j < n + 1 then x ⟨j, h⟩ else 0

lemma Dform (d n m : ℕ) (hm : m ≤ n) (x : Fin (n + 1) → K) :
    eval₂ f x (pderiv ⟨m, by omega⟩ (X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ)) =
      (d : K) * y x n ^ (d - 1) * (if n = m then 1 else 0) +
      ∑ j ∈ range n, (((d - 1 : ℕ) : K) * y x j ^ (d - 1 - 1) * (if j = m then 1 else 0) * y x (j + 1)
        + y x j ^ (d - 1) * (if j + 1 = m then 1 else 0)) := by
  rw [map_add, eval₂_add, pd_pow, map_sum, eval₂_sum]
  simp_rw [pd_mono]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  · simp [y, Fin.ext_iff]
    rfl
  · refine sum_congr rfl fun i _ => ?_
    simp [y, Fin.ext_iff, Fin.val_succ]
    rfl

lemma Pform (d n : ℕ) (x : Fin (n + 1) → K) :
    eval₂ f x (X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ) =
      y x n ^ d + ∑ j ∈ range n, y x j ^ (d - 1) * y x (j + 1) := by
  rw [eval₂_add, eval₂_sum, ← Fin.sum_univ_eq_sum_range]
  simp [y]
  rfl

lemma Esimp (d n m : ℕ) (hm : m ≤ n) (x : Fin (n + 1) → K) :
    eval₂ f x (pderiv ⟨m, by omega⟩ (X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ)) =
      (d : K) * y x n ^ (d - 1) * (if n = m then 1 else 0) +
      ((if m < n then ((d - 1 : ℕ) : K) * y x m ^ (d - 1 - 1) * y x (m + 1) else 0) +
        (if 0 < m then y x (m - 1) ^ (d - 1) else 0)) := by
  rw [Dform f d n m hm x, sum_add_distrib]
  congr 1
  congr 1
  · simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [sum_ite_eq']
    simp
  · simp only [mul_ite, mul_one, mul_zero]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq']
      simp
      omega

lemma key (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (yy : ℕ → K)
    (hE : ∀ m ≤ n, (if m < n then ((d - 1 : ℕ) : K) * yy m ^ (d - 1 - 1) * yy (m + 1) else 0) +
        (if 0 < m then yy (m - 1) ^ (d - 1) else 0) = 0)
    (hP : yy n ^ d + ∑ j ∈ range n, yy j ^ (d - 1) * yy (j + 1) = 0) :
    ∀ j ≤ n, yy j = 0 := by
  rcases Nat.lt_or_ge 2 d with h3 | h2
  · have low : ∀ s, s < n → yy (n - 1 - s) = 0 := by
      intro s
      induction s with
      | zero =>
        intro _
        have := hE n le_rfl
        simp [hn] at this
        exact this.1
      | succ s ih =>
        intro hs
        have h1 := ih (by omega)
        have := hE (n - 1 - s) (by omega)
        rw [if_pos (by omega), if_pos (by omega), h1, zero_pow (by omega)] at this
        have e : n - 1 - s - 1 = n - 1 - (s + 1) := by omega
        rw [e] at this
        simp at this
        exact this.1
    have lowj : ∀ j < n, yy j = 0 := fun j hj => by
      have := low (n - 1 - j) (by omega)
      rwa [show n - 1 - (n - 1 - j) = j by omega] at this
    have hs : ∑ j ∈ range n, yy j ^ (d - 1) * yy (j + 1) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [lowj j (mem_range.mp hj), zero_pow (by omega), zero_mul]
    rw [hs, add_zero] at hP
    have hn0 : yy n = 0 := pow_eq_zero_iff (by omega) |>.mp hP
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact lowj j h
    · rw [show j = n by omega]; exact hn0
  · have d2 : d = 2 := by omega
    subst d2
    have hE' : ∀ m ≤ n, (if m < n then yy (m + 1) else 0) + (if 0 < m then yy (m - 1) else 0) = 0 := by
      intro m hm
      have := hE m hm
      simpa using this
    have odd0 : ∀ t, 2 * t + 1 ≤ n → yy (2 * t + 1) = 0 := by
      intro t
      induction t with
      | zero =>
        intro h
        have := hE' 0 (by omega)
        simpa [hn] using this
      | succ t ih =>
        intro h
        have := hE' (2 * t + 2) (by omega)
        rw [if_pos (by omega), if_pos (by omega), show 2 * t + 2 - 1 = 2 * t + 1 by omega,
          ih (by omega), add_zero] at this
        rw [show 2 * (t + 1) + 1 = 2 * t + 2 + 1 by ring]
        exact this
    have even : ∀ t, 2 * t ≤ n → yy (2 * t) = (-1) ^ t * yy 0 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro h
        have := hE' (2 * t + 1) (by omega)
        rw [if_pos (by omega), if_pos (by omega), show 2 * t + 1 - 1 = 2 * t by omega,
          ih (by omega)] at this
        rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, pow_succ]
        linear_combination this
    have y00 : yy 0 = 0 := by
      rcases Nat.even_or_odd n with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hsum : ∑ j ∈ range n, yy j ^ (2 - 1) * yy (j + 1) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hj := mem_range.mp hj
          rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [show j + 1 = 2 * r + 1 by omega, odd0 r (by omega), mul_zero]
          · rw [hr, odd0 r (by omega)]; simp
        rw [hsum, add_zero] at hP
        have h1 : yy n = 0 := pow_eq_zero_iff (by omega) |>.mp hP
        have := even s (by omega)
        rw [show 2 * s = n by omega, h1] at this
        have hne : ((-1 : K) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp this.symm).resolve_left hne
      · have := hE' n le_rfl
        rw [if_neg (by omega), if_pos hn, zero_add, show n - 1 = 2 * s by omega, even s (by omega)] at this
        have hne : ((-1 : K) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp this).resolve_left hne
    intro j hj
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show j = 2 * r by omega, even r (by omega), y00, mul_zero]
    · rw [hr, odd0 r (by omega)]

end OMA.P_mo_379975

open MvPolynomial Finset OMA.P_mo_379975 in
theorem OMA.solution : type_of% @OMA.S_mo_379975.main := by
  intro F _ p _ _ d n hd hn
  dsimp only
  set K := AlgebraicClosure F
  set f := algebraMap F K
  have hcast : ((d : ℕ) : K) = 0 ↔ p ∣ d := by
    rw [← map_natCast f, map_eq_zero_iff f f.injective]
    exact CharP.cast_eq_zero_iff F p d
  by_cases hpd : p ∣ d
  · rw [if_pos hpd]
    have hp2 := (Fact.out : p.Prime).two_le
    have hd2 : 2 ≤ d := le_trans hp2 (Nat.le_of_dvd hd hpd)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg (eval (Pi.single (Fin.last n) (1 : F))) h
      simp [Fin.castSucc_ne_last, zero_pow (show d - 1 ≠ 0 by omega)] at this
    · refine (isHomogeneous_X_pow _ d).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
      have := (isHomogeneous_X_pow (R := F) i.castSucc (d - 1)).mul (isHomogeneous_X F i.succ)
      rwa [show d - 1 + 1 = d by omega] at this
    · intro x hx hP
      by_contra hall
      push_neg at hall
      apply hx
      have hz := key d n hd2 hn (y x) (fun m hm => by
        have := hall ⟨m, by omega⟩
        rw [Esimp f d n m hm x, hcast.mpr hpd] at this
        simpa using this) (by rw [← Pform f d n x]; exact hP)
      funext i
      have := hz i.val (by omega)
      simp [y] at this
      exact this (by omega)
  · rw [if_neg hpd]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg (eval (Pi.single (0 : Fin (n + 1)) (1 : F))) h
      simp [Pi.single_apply, zero_pow (show d ≠ 0 by omega)] at this
    · exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow _ d
    · intro x hx hP
      by_contra hall
      push_neg at hall
      apply hx
      funext k
      have := hall k
      rw [map_sum, eval₂_sum] at this
      simp_rw [pd_pow] at this
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [sum_ite_eq'] at this
      simp only [mem_univ, if_true] at this
      have hdK : ((d : ℕ) : K) ≠ 0 := fun h => hpd (hcast.mp h)
      rcases Nat.eq_zero_or_pos (d - 1) with h1 | h1
      · rw [h1] at this; simp [hdK] at this
      · exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp this).resolve_left hdK)
