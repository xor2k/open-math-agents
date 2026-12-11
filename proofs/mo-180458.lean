import OMAStatements.S_mo_180458
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open OMA.S_mo_180458

namespace OMA.Mo180458

private theorem fold_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (l : List ℕ) (a : R) :
    l.foldl (fun b i => b + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]

private theorem range_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (List.range n).foldl (fun b i => b + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  rw [fold_sum, zero_add]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem mul_sum (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f g k = ∑ i ∈ Finset.range (k + 1), f i * g (k - i) :=
  range_sum _ _

private theorem mul_monom (n : ℕ) (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    polyMul (monomPoly n c) f k = if n ≤ k then c * f (k - n) else 0 := by
  rw [mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp [monomPoly]
    · intro i _ hi
      simp [monomPoly, hi]
    · simp [Finset.mem_range, Nat.lt_succ_of_le h]
  · apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ n := by
      have := Finset.mem_range.mp hi
      omega
    simp [monomPoly, hne]

@[local simp] private theorem mul_const (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    polyMul (constPoly c) f k = c * f k := by
  exact (mul_monom 0 c f k).trans (by simp)

@[local simp] private theorem const_zero (k : ℕ) : constPoly 0 k = 0 := by simp [constPoly]

private theorem mul_add_left (f g h : ℕ → ℚ) (k : ℕ) :
    polyMul (polyAdd f g) h k = polyMul f h k + polyMul g h k := by
  simp only [mul_sum, polyAdd, add_mul, Finset.sum_add_distrib]

@[local simp] private theorem mul_zero_right (f : ℕ → ℚ) (k : ℕ) :
    polyMul f (constPoly 0) k = 0 := by simp [mul_sum]

private def coeff (P : List (ℕ → ℚ)) (j : ℕ) := P.getD j (constPoly 0)

@[local simp] private theorem coeff_nil (j : ℕ) : coeff [] j = constPoly 0 := by
  cases j <;> rfl

@[local simp] private theorem coeff_head (a : ℕ → ℚ) (P : List (ℕ → ℚ)) :
    coeff (a :: P) 0 = a := rfl

@[local simp] private theorem coeff_tail (a : ℕ → ℚ) (P : List (ℕ → ℚ)) (j : ℕ) :
    coeff (a :: P) (j + 1) = coeff P j := rfl

@[local simp] private theorem coeff_add (P Q : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opAdd P Q) j k = coeff P j k + coeff Q j k := by
  induction P generalizing Q j with
  | nil => simp [opAdd]
  | cons a P ih =>
    cases Q with
    | nil => simp [opAdd]
    | cons b Q => cases j <;> simp [opAdd, polyAdd, ih]

@[local simp] private theorem coeff_neg (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opNeg P) j k = -coeff P j k := by
  induction P generalizing j with
  | nil => simp [opNeg]
  | cons a P ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

@[local simp] private theorem coeff_scale (a : ℕ → ℚ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opScale a P) j k = polyMul a (coeff P j) k := by
  induction P generalizing j with
  | nil => simp [opScale]
  | cons b P ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

@[local simp] private theorem coeff_deriv (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (P.map polyDeriv) j k = ((k + 1 : ℕ) : ℚ) * coeff P j (k + 1) := by
  induction P generalizing j with
  | nil => simp
  | cons b P ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

@[local simp] private theorem coeff_D (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opLeftD P) j k =
      ((k + 1 : ℕ) : ℚ) * coeff P j (k + 1) +
        match j with
        | 0 => 0
        | j + 1 => coeff P j k := by
  cases j <;> simp [opLeftD]

private def Top {α : Type*} (f : ℕ → α → ℚ) (n : ℕ) : Prop :=
  (∃ i, f n i ≠ 0) ∧ ∀ j, n < j → ∀ i, f j i = 0

private theorem top_exists {α : Type*} {f : ℕ → α → ℚ}
    (h : ∃ n i, f n i ≠ 0) (b : ∃ m, ∀ j, m < j → ∀ i, f j i = 0) :
    ∃ n, Top f n := by
  obtain ⟨m, hm⟩ := b
  induction m with
  | zero =>
    obtain ⟨n, i, hi⟩ := h
    have hn : n = 0 := by
      by_contra ht
      exact hi (hm n (by omega) i)
    subst n
    exact ⟨0, ⟨i, hi⟩, hm⟩
  | succ m ih =>
    by_cases hn : ∃ i, f (m + 1) i ≠ 0
    · exact ⟨m + 1, hn, hm⟩
    · apply ih
      intro j hj i
      by_cases he : j = m + 1
      · subst j
        by_contra hz
        exact hn ⟨i, hz⟩
      · exact hm j (by omega) i

private theorem poly_top {f : ℕ → ℚ} (hf : isPoly f) (hn : ∃ k, f k ≠ 0) :
    ∃ n, f n ≠ 0 ∧ ∀ k, n < k → f k = 0 := by
  obtain ⟨n, hn₁, hn₂⟩ := top_exists (f := fun k (_ : Unit) => f k)
    (by obtain ⟨k, hk⟩ := hn; exact ⟨k, (), hk⟩)
    (by obtain ⟨d, hd⟩ := hf; exact ⟨d, fun k hk _ => hd k hk⟩)
  obtain ⟨_, hn₁⟩ := hn₁
  exact ⟨n, hn₁, fun k hk => hn₂ k hk ()⟩

private theorem mul_top_value {f g : ℕ → ℚ} {n m : ℕ}
    (hf : ∀ k, n < k → f k = 0) (hg : ∀ k, m < k → g k = 0) :
    polyMul f g (n + m) = f n * g m := by
  rw [mul_sum, Finset.sum_eq_single n]
  · rw [show n + m - n = m by omega]
  · intro j _ hj
    by_cases hn : n < j
    · rw [hf j hn, zero_mul]
    · rw [hg _ (by omega), mul_zero]
  · simp [Finset.mem_range, show n < n + m + 1 by omega]

private theorem mul_nonzero {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g)
    (hnf : ∃ k, f k ≠ 0) (hng : ∃ k, g k ≠ 0) :
    ∃ k, polyMul f g k ≠ 0 := by
  obtain ⟨n, hn, hn'⟩ := poly_top hf hnf
  obtain ⟨m, hm, hm'⟩ := poly_top hg hng
  exact ⟨n + m, by rw [mul_top_value hn' hm']; exact mul_ne_zero hn hm⟩

private theorem coeff_bound (P : List (ℕ → ℚ)) :
    ∀ j, P.length ≤ j → coeff P j = constPoly 0 := by
  induction P with
  | nil => simp
  | cons a P ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j => exact ih j (by simpa using hj)

private theorem coeff_poly {P : List (ℕ → ℚ)} (h : opIsPoly P) (j : ℕ) :
    isPoly (coeff P j) := by
  induction P generalizing j with
  | nil => exact ⟨0, by simp⟩
  | cons a P ih =>
    cases j with
    | zero => exact h a (by simp)
    | succ j => exact ih (fun f hf => h f (by simp [hf])) j

private theorem mul_zero_coeff_left (P Q : List (ℕ → ℚ))
    (h : ∀ j k, coeff P j k = 0) (j k : ℕ) : coeff (opMul P Q) j k = 0 := by
  induction P generalizing Q with
  | nil => simp [opMul]
  | cons a P ih =>
    have ha : a = constPoly 0 := funext (fun k => by simpa using h 0 k)
    simp [opMul, ha, ih _ (fun j k => h (j + 1) k)]

private theorem mul_zero_coeff_right (P Q : List (ℕ → ℚ))
    (h : ∀ j k, coeff Q j k = 0) (j k : ℕ) : coeff (opMul P Q) j k = 0 := by
  induction P generalizing Q with
  | nil => simp [opMul]
  | cons a P ih =>
    have hD (j k : ℕ) : coeff (opLeftD Q) j k = 0 := by
      cases j <;> simp [h]
    have hQ : coeff Q j = constPoly 0 := funext (fun k => by simpa using h j k)
    simp [opMul, hQ, ih _ hD]

private theorem mul_high (P Q : List (ℕ → ℚ)) (n m : ℕ)
    (hP : ∀ j, n < j → ∀ k, coeff P j k = 0)
    (hQ : ∀ j, m < j → ∀ k, coeff Q j k = 0) :
    (∀ j, n + m < j → ∀ k, coeff (opMul P Q) j k = 0) ∧
    ∀ k, coeff (opMul P Q) (n + m) k = polyMul (coeff P n) (coeff Q m) k := by
  induction P generalizing Q n m with
  | nil => simp [opMul]
  | cons a P ih =>
    cases n with
    | zero =>
      have hz (j k : ℕ) : coeff P j k = 0 := hP (j + 1) (by omega) k
      constructor
      · intro j hj k
        have hq : coeff Q j = constPoly 0 := funext (fun l => by simpa using hQ j (by omega) l)
        simp [opMul, hq, mul_zero_coeff_left _ _ hz]
      · intro k
        simp [opMul, mul_zero_coeff_left _ _ hz]
    | succ n =>
      have hD (j : ℕ) (hj : m + 1 < j) (k : ℕ) : coeff (opLeftD Q) j k = 0 := by
        cases j with
        | zero => omega
        | succ j => simp [hQ _ (by omega : m < j), hQ _ (by omega : m < j + 1)]
      have htop : coeff (opLeftD Q) (m + 1) = coeff Q m := by
        funext k
        simp [hQ _ (by omega : m < m + 1)]
      obtain ⟨hb, ht⟩ := ih (opLeftD Q) n (m + 1)
        (fun j hj k => hP (j + 1) (by omega) k) hD
      have hs : n + 1 + m = n + (m + 1) := by omega
      have ha (j : ℕ) (hj : m < j) : coeff Q j = constPoly 0 :=
        funext (fun k => by simpa using hQ j hj k)
      constructor
      · intro j hj k
        simp [opMul, ha j (by omega), hb j (by omega)]
      · intro k
        simp [opMul, ha _ (by omega : m < n + (m + 1)), hs, ht, htop]

private theorem op_top {P : List (ℕ → ℚ)} (h : ¬ ∀ j k, coeff P j k = 0) :
    ∃ n, Top (coeff P) n := by
  apply top_exists
  · push Not at h
    exact h
  · exact ⟨P.length, fun j hj k => by rw [coeff_bound P j hj.le]; simp⟩

private theorem eq_const_of_unit {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g)
    (h : ∀ k, polyMul f g k = constPoly 1 k) :
    ∃ c : ℚ, c ≠ 0 ∧ f = constPoly c := by
  have h0 := h 0
  rw [mul_sum] at h0
  simp [constPoly] at h0
  have hf0 : f 0 ≠ 0 := by
    intro he
    simp [he] at h0
  have hg0 : g 0 ≠ 0 := by
    intro he
    simp [he] at h0
  obtain ⟨n, hn, hn'⟩ := poly_top hf ⟨0, hf0⟩
  obtain ⟨m, hm, hm'⟩ := poly_top hg ⟨0, hg0⟩
  have hz : n + m = 0 := by
    by_contra ht
    have he := h (n + m)
    rw [mul_top_value hn' hm', constPoly, if_neg ht] at he
    exact mul_ne_zero hn hm he
  refine ⟨f 0, hf0, funext fun k => ?_⟩
  cases k with
  | zero => rfl
  | succ k => simpa [constPoly] using hn' (k + 1) (by omega)

private theorem operator_units (P : List (ℕ → ℚ)) (hP : opIsPoly P) :
    (∃ Q : List (ℕ → ℚ), opIsPoly Q ∧
        opEq (opMul P Q) [constPoly 1] ∧ opEq (opMul Q P) [constPoly 1]) ↔
      (∃ c : ℚ, c ≠ 0 ∧ opEq P [constPoly c]) := by
  constructor
  · rintro ⟨Q, hQ, hPQ, _⟩
    change ∀ j k, coeff (opMul P Q) j k = coeff [constPoly 1] j k at hPQ
    have hp : ¬ ∀ j k, coeff P j k = 0 := by
      intro hz
      have hh := hPQ 0 0
      rw [mul_zero_coeff_left _ _ hz] at hh
      norm_num [constPoly] at hh
    have hq : ¬ ∀ j k, coeff Q j k = 0 := by
      intro hz
      have hh := hPQ 0 0
      rw [mul_zero_coeff_right _ _ hz] at hh
      norm_num [constPoly] at hh
    obtain ⟨n, hn, hbP⟩ := op_top hp
    obtain ⟨m, hm, hbQ⟩ := op_top hq
    have ht := (mul_high P Q n m hbP hbQ).2
    have hs : n + m = 0 := by
      by_contra hs
      obtain ⟨k, hk⟩ := mul_nonzero (coeff_poly hP n) (coeff_poly hQ m) hn hm
      apply hk
      rw [← ht, hPQ, coeff_bound]
      · simp
      · simp
        omega
    have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst n
    subst m
    obtain ⟨c, hc, he⟩ := eq_const_of_unit (coeff_poly hP 0) (coeff_poly hQ 0)
      (fun k => (ht k).symm.trans (hPQ 0 k))
    refine ⟨c, hc, ?_⟩
    change ∀ j k, coeff P j k = coeff [constPoly c] j k
    intro j k
    cases j with
    | zero => simp [he]
    | succ j => simpa using hbP (j + 1) (by omega) k
  · rintro ⟨c, hc, he⟩
    change ∀ j k, coeff P j k = coeff [constPoly c] j k at he
    have hcoeff (j : ℕ) : coeff P j = coeff [constPoly c] j := funext (he j)
    refine ⟨[constPoly c⁻¹], ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      exact ⟨0, fun k hk => by simp [constPoly, Nat.ne_of_gt hk]⟩
    · change ∀ j k, coeff (opMul P [constPoly c⁻¹]) j k = coeff [constPoly 1] j k
      cases P with
      | nil =>
        have hh := he 0 0
        simp [constPoly] at hh
        exact (hc hh.symm).elim
      | cons a P =>
        have ha : a = constPoly c := hcoeff 0
        have hz (j k : ℕ) : coeff P j k = 0 := by simpa using he (j + 1) k
        intro j k
        cases j <;> by_cases hk : k = 0 <;>
          simp [opMul, ha, mul_zero_coeff_left _ _ hz, constPoly, hk, hc]
    · change ∀ j k, coeff (opMul [constPoly c⁻¹] P) j k = coeff [constPoly 1] j k
      intro j k
      cases j <;> by_cases hk : k = 0 <;> simp [opMul, hcoeff, constPoly, hk, hc]

@[local simp] private theorem mul_one_right (f : ℕ → ℚ) (k : ℕ) :
    polyMul f (constPoly 1) k = f k := by
  rw [mul_sum, Finset.sum_eq_single k]
  · simp [constPoly]
  · intro j hj hne
    have := Finset.mem_range.mp hj
    have : k - j ≠ 0 := by omega
    simp [constPoly, this]
  · simp

private theorem D_pow (n : ℕ) : opLeftD (opPowD n) = opPowD (n + 1) := by
  have hd (c : ℚ) : polyDeriv (constPoly c) = constPoly 0 := by
    funext k
    simp [polyDeriv, constPoly]
  have ha : polyAdd (constPoly 0) (constPoly 0) = constPoly 0 := by
    funext k
    simp [polyAdd]
  induction n with
  | zero => simp [opLeftD, opPowD, hd, ha, opAdd]
  | succ n ih =>
    change opLeftD (constPoly 0 :: opPowD n) = constPoly 0 :: opPowD (n + 1)
    have he (Q : List (ℕ → ℚ)) : opLeftD (constPoly 0 :: Q) = constPoly 0 :: opLeftD Q := by
      simp [opLeftD, opAdd, hd, ha]
    rw [he, ih]

@[local simp] private theorem pow_at (n j : ℕ) :
    coeff (opPowD n) j = if j = n then constPoly 1 else constPoly 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp [opPowD]
  | succ n ih =>
    cases j with
    | zero => simp [opPowD]
    | succ j => simp [opPowD, ih]

private theorem mul_pow (P : List (ℕ → ℚ)) (n j k : ℕ) :
    coeff (opMul P (opPowD n)) j k = if n ≤ j then coeff P (j - n) k else 0 := by
  induction P generalizing n with
  | nil => simp [opMul]
  | cons a P ih =>
    simp only [opMul, coeff_add, coeff_scale, pow_at, D_pow, ih]
    by_cases h : j < n
    · simp [show j ≠ n by omega, show ¬ n + 1 ≤ j by omega, show ¬ n ≤ j by omega]
    · by_cases he : j = n
      · subst j
        simp
      · have hh : j - n = (j - (n + 1)) + 1 := by omega
        simp [he, show n + 1 ≤ j by omega, show n ≤ j by omega, hh]

@[local simp] private theorem op_mul_one_right (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opMul P [constPoly 1]) j k = coeff P j k := by
  simpa [opPowD] using mul_pow P 0 j k

private theorem triangular (N : ℕ) :
    opMat2IsId (opMat2Mul [constPoly 1] (opPowD N) [] [constPoly 1]
      [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]) ∧
    opMat2IsId (opMat2Mul [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]
      [constPoly 1] (opPowD N) [] [constPoly 1]) := by
  simp only [opMat2IsId, opMat2Mul]
  repeat' apply And.intro
  all_goals
    change ∀ j k, coeff _ j k = coeff _ j k
    intro j k
    first
    | rfl
    | simp [opMul, mul_zero_coeff_right]

@[local simp] private theorem mul_single (a : ℕ → ℚ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opMul [a] P) j k = polyMul a (coeff P j) k := by
  simp [opMul]

@[local simp] private theorem mul_pair (a b : ℕ → ℚ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (opMul [a, b] P) j k =
      polyMul a (coeff P j) k + polyMul b (coeff (opLeftD P) j) k := by
  simp [opMul]

@[local simp] private theorem comm_single (a : ℕ → ℚ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (commOpMul [a] P) j k = polyMul a (coeff P j) k := by
  cases j <;> simp [commOpMul]

@[local simp] private theorem comm_pair (a b : ℕ → ℚ) (P : List (ℕ → ℚ)) (j k : ℕ) :
    coeff (commOpMul [a, b] P) j k =
      polyMul a (coeff P j) k + match j with
      | 0 => 0
      | j + 1 => polyMul b (coeff P j) k := by
  rcases j with _ | _ | j <;> simp [commOpMul]

private theorem neg_monom (n : ℕ) (c : ℚ) :
    (fun k => -monomPoly n c k) = monomPoly n (-c) := by
  funext k
  by_cases hk : k = n <;> simp [monomPoly, hk]

private theorem neg_const (c : ℚ) :
    (fun k => -constPoly c k) = constPoly (-c) := neg_monom 0 c

private theorem linear_nonunit (c : ℚ) (hc : c ≠ 0) :
    ¬ ∃ g : ℕ → ℚ, isPoly g ∧
        ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 c)) g k = constPoly 1 k := by
  rintro ⟨g, hg, he⟩
  have hf : isPoly (polyAdd (constPoly 1) (monomPoly 1 c)) := by
    refine ⟨1, fun k hk => ?_⟩
    simp [polyAdd, constPoly, monomPoly, show k ≠ 0 by omega, show k ≠ 1 by omega]
  obtain ⟨d, _, hd⟩ := eq_const_of_unit hf hg he
  exact hc (by simpa [polyAdd, constPoly, monomPoly] using congrFun hd 1)

private theorem positive_matrix :
    let p11 := [polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1]
    let p12 := [constPoly 0, constPoly 1]
    let p21 := [monomPoly 2 1]
    let p22 := [constPoly 1]
    let inv11 := [constPoly 1]
    let inv12 := opNeg [constPoly 0, constPoly 1]
    let inv21 := opNeg [monomPoly 2 1]
    let inv22 := [constPoly 1, monomPoly 2 1]
    opMat2IsId (opMat2Mul p11 p12 p21 p22 inv11 inv12 inv21 inv22) ∧
    opMat2IsId (opMat2Mul inv11 inv12 inv21 inv22 p11 p12 p21 p22) ∧
    opEq (commDet2 p11 p12 p21 p22) [polyAdd (constPoly 1) (monomPoly 1 2)] ∧
    ¬ ∃ g : ℕ → ℚ, isPoly g ∧
        ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g k = constPoly 1 k := by
  dsimp only
  have hn₁ : opNeg [constPoly 0, constPoly 1] = [constPoly 0, constPoly (-1)] := by
    simp only [opNeg, List.map_cons, List.map_nil, neg_const, neg_zero]
  have hn₂ : opNeg [monomPoly 2 1] = [monomPoly 2 (-1)] := by
    simp only [opNeg, List.map_cons, List.map_nil, neg_monom]
  rw [hn₁, hn₂]
  refine ⟨?_, ?_, ?_, linear_nonunit 2 (by norm_num)⟩
  all_goals
    simp only [opMat2IsId, opMat2Mul, commDet2]
    repeat' apply And.intro
    all_goals
      change ∀ j k, coeff _ j k = coeff _ j k
      intro j k
      rcases j with _ | _ | _ | j
      all_goals
        simp [mul_add_left, mul_monom, polyAdd]
      all_goals
        rcases k with _ | _ | _ | _ | _ | k
        all_goals
          norm_num [constPoly, monomPoly, polyAdd] <;>
            first
            | omega
            | split_ifs <;> first | omega | norm_num

private theorem negative_matrix :
    let q11 := [constPoly 1, monomPoly 2 1]
    let q12 := [constPoly 0, constPoly 1]
    let q21 := [monomPoly 2 1]
    let q22 := [constPoly 1]
    opEq (commDet2 q11 q12 q21 q22) [constPoly 1] ∧
    ¬ ∃ R11 R12 R21 R22 : List (ℕ → ℚ),
        opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
        opMat2IsId (opMat2Mul q11 q12 q21 q22 R11 R12 R21 R22) := by
  dsimp only
  constructor
  · intro j k
    change coeff _ j k = coeff _ j k
    rcases j with _ | _ | j <;> simp [commDet2]
  · rintro ⟨R, S, T, U, hR, _, _, _, h⟩
    obtain ⟨ha, _, hb, _⟩ := h
    change ∀ j k, coeff (opAdd (opMul [constPoly 1, monomPoly 2 1] R)
      (opMul [constPoly 0, constPoly 1] T)) j k = coeff [constPoly 1] j k at ha
    change ∀ j k, coeff (opAdd (opMul [monomPoly 2 1] R)
      (opMul [constPoly 1] T)) j k = coeff [] j k at hb
    apply linear_nonunit (-2) (by norm_num)
    refine ⟨coeff R 0, coeff_poly hR 0, fun k => ?_⟩
    have ha' := ha 0 k
    have hb' := hb 0 (k + 1)
    simp [mul_monom] at ha' hb'
    rw [mul_add_left, mul_const, mul_monom]
    rcases k with _ | _ | k
    · norm_num at ha' hb' ⊢
      linarith
    · norm_num at ha' hb' ⊢
      linarith
    · have h₁ : k + 1 + 1 - 2 = k := by omega
      have h₃ : k + 1 + 1 - 1 = k + 1 := by omega
      simp [h₁, h₃, show 2 ≤ k + 1 + 1 by omega, show 1 ≤ k + 1 + 1 by omega] at ha' hb' ⊢
      linear_combination ha' - ((k : ℚ) + 3) * hb'

private theorem cartan (c c' : (ℕ → Fin 3 → ℝ) → ℝ) (r : ℕ) (j : Fin 3) :
    lieCartan (scaleForm c' (basisForm r j)) (scaleForm c (basisForm r j)) =
      addForm (scaleForm c' (basisForm r j)) (scaleForm c (basisForm (r + 1) j)) := by
  funext s i p
  cases s <;> simp [lieCartan, addForm, scaleForm, basisForm]

private theorem on_solution (u v w : ℝ) (k : ℕ) :
    sysF1 k (solCurve u v w) = 0 ∧ sysF2 k (solCurve u v w) = 0 := by
  have hmid (i : ℕ) : solCurve u v w i 1 = if i = 0 then w else 0 := by
    rcases i with _ | _ | i <;> rfl
  cases k with
  | zero =>
    norm_num [sysF1, sysF2, solCurve]
    ring
  | succ k =>
    constructor
    · simp [sysF1, solCurve]
    · rw [sysF2, range_sum]
      have hsum : (∑ i ∈ Finset.range (k + 1 + 1),
          (Nat.choose (k + 1) i : ℝ) * solCurve u v w i 1 *
            solCurve u v w (k + 1 - i) 1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases h : i = 0 <;> simp [hmid, h]
      rw [hsum]
      simp [solCurve]

private theorem eq_of_zero_deriv {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y := by
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ)
  · exact fun t => (hf t).differentiableAt
  · intro t
    rw [(hf t).hasFDerivAt.fderiv]
    simp

private theorem obstruction (a h : (ℕ → Fin 3 → ℝ) → ℝ)
    (ha : ∀ p, a p ≠ 0) :
    ¬ (∀ u v w : ℝ,
      HasDerivAt (fun t => h (solCurve t v w)) (-w * a (solCurve u v w)) u ∧
      HasDerivAt (fun t => h (solCurve u t w)) (a (solCurve u v w)) v ∧
      HasDerivAt (fun t => h (solCurve u v t)) 0 w) := by
  intro hd
  have he : (fun t => h (solCurve t 0 0)) = (fun t => h (solCurve t 0 1)) :=
    funext fun t => eq_of_zero_deriv (fun w => (hd t 0 w).2.2) 0 1
  have h0 : HasDerivAt (fun t => h (solCurve t 0 1)) 0 0 := by
    rw [← he]
    simpa using (hd 0 0 0).1
  have hz := (hd 0 0 1).1.unique h0
  exact ha _ (by simpa using hz)

end OMA.Mo180458

open OMA.Mo180458

theorem OMA.solution : type_of% @OMA.S_mo_180458.main := by
  refine ⟨⟨cartan, on_solution, ?_⟩, operator_units,
    ⟨triangular, positive_matrix, negative_matrix⟩,
    ⟨fun a ha => mul_ne_zero ha ha, obstruction⟩, ?_, ?_⟩
  · intro c₁ c₂ h₁ h₂
    simpa using And.intro h₁ h₂
  · intro a b c d h
    by_cases ha : a = 0
    · right
      apply mul_ne_zero _ h
      intro hc
      simp [ha, hc] at h
    · exact Or.inl (mul_ne_zero ha h)
  · dsimp only
    intro x₁ x₂ x₃ d
    refine ⟨?_, hasDerivAt_const _ _, ?_, ?_, hasDerivAt_const _ _,
      hasDerivAt_id' _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
    · simpa using (hasDerivAt_id' x₁).add_const (x₃ * d)
    · simpa using ((hasDerivAt_id' x₃).mul_const d).const_add x₁
    · simpa using ((hasDerivAt_id' d).const_mul x₃).const_add x₁
