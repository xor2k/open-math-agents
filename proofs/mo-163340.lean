import OMAStatements.S_mo_163340
import Mathlib

namespace OMA.S_mo_163340.ProofHelpers

open Finset

private lemma sumRange_eq (m : Nat) (f : Nat → Int) :
    sumRange m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange, sum_range_succ, ih]

private lemma shift_sum (d s x y u v : Nat) (hs : x + y = s + u + v)
    (f : Nat → Int) (g : Nat → Nat → Int)
    (hz : ∀ i j, i < u ∨ j < v → g i j = 0) :
    (∑ a ∈ range (d + s + 1),
      if x ≤ a + u ∧ y ≤ d + s - a + v then
        f a * g (a + u - x) (d + s - a + v - y)
      else 0) =
    ∑ i ∈ range (d + 1), f (i + x - u) * g i (d - i) := by
  classical
  have guard (a : Nat) (ha :
      (if x ≤ a + u ∧ y ≤ d + s - a + v then
        f a * g (a + u - x) (d + s - a + v - y) else 0) ≠ 0) :
      x ≤ a + u ∧ y ≤ d + s - a + v := by
    by_contra hn
    simp [hn] at ha
  refine sum_bij_ne_zero (fun a _ _ => a + u - x) ?_ ?_ ?_ ?_
  · intro a ha hn
    have := guard a hn
    simp only [mem_range] at ha ⊢
    omega
  · intro a ha hn b hb hm he
    have := guard a hn
    have := guard b hm
    omega
  · intro i hi hn
    simp only [mem_range] at hi
    have h₁ : u ≤ i + x := by
      by_contra h
      exact hn (by rw [hz i (d - i) (Or.inl (by omega)), mul_zero])
    have h₂ : v ≤ d - i + y := by
      by_contra h
      exact hn (by rw [hz i (d - i) (Or.inr (by omega)), mul_zero])
    let a := i + x - u
    have ha : a < d + s + 1 := by dsimp [a]; omega
    have hc : x ≤ a + u ∧ y ≤ d + s - a + v := by dsimp [a]; omega
    have hx : a + u - x = i := by dsimp [a]; omega
    have hy : d + s - a + v - y = d - i := by dsimp [a]; omega
    exact ⟨a, mem_range.mpr ha, by rwa [if_pos hc, hx, hy], hx⟩
  · intro a ha hn
    have hc := guard a hn
    simp only [mem_range] at ha
    rw [if_pos hc, show a + u - x + x - u = a by omega,
      show d + s - a + v - y = d - (a + u - x) by omega]

private lemma weighted_step (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (h : isBalanced M s) (f : Nat → Int) :
    sumRange (d + s + 1) (fun a => f a * urnStep M P a (d + s - a)) =
    sumRange (d + 1) (fun i =>
      (f (i + M.αp1 - 1) * (i : Int) + f (i + M.γ) * ((d - i : Nat) : Int)) *
        P i (d - i)) := by
  simp only [sumRange_eq, urnStep, mul_add, mul_ite, mul_zero, sum_add_distrib]
  have hr := shift_sum d s M.αp1 M.β 1 0 (by simpa using h.1) f
    (fun i j => (i : Int) * P i j) (by
      intro i j hij
      have : i = 0 := by omega
      simp [this])
  have hb := shift_sum d s M.γ M.δp1 0 1 (by simpa using h.2) f
    (fun i j => (j : Int) * P i j) (by
      intro i j hij
      have : j = 0 := by omega
      simp [this])
  simp only [Nat.add_zero, Nat.sub_zero] at hr hb
  rw [hr, hb, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private lemma mass_step (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (h : isBalanced M s) :
    totalMass (d + s) (urnStep M P) = (d : Int) * totalMass d P := by
  have hw := weighted_step M s d P h (fun _ => 1)
  simp only [one_mul] at hw
  unfold totalMass
  rw [hw]
  simp only [sumRange_eq, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega : i ≤ d)]
  ring

private lemma moment_step (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (h : isBalanced M s) :
    redMoment (d + s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  unfold redMoment totalMass
  rw [weighted_step M s d P h (fun a => (a : Int))]
  simp only [sumRange_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega : i ≤ d), Nat.cast_add i M.γ]
  by_cases hp : 1 ≤ i + M.αp1
  · rw [Nat.cast_sub hp, Nat.cast_add, Nat.cast_one]
    ring
  · have : i = 0 := by omega
    simp [this]

private lemma homog_step (M : UrnMatrix) (s d : Nat) (P : BivarPoly)
    (h : isBalanced M s) (hP : isHomog d P) :
    isHomog (d + s) (urnStep M P) := by
  intro a b hab
  have hr := h.1
  have hb := h.2
  have zr (hc : M.αp1 ≤ a + 1 ∧ M.β ≤ b) :
      P (a + 1 - M.αp1) (b - M.β) = 0 := hP _ _ (by omega)
  have zb (hc : M.γ ≤ a ∧ M.δp1 ≤ b + 1) :
      P (a - M.γ) (b + 1 - M.δp1) = 0 := hP _ _ (by omega)
  unfold urnStep
  split_ifs <;> simp_all

private lemma initial (a b : Nat) (f : Nat → Int) :
    sumRange (a + b + 1) (fun i => f i * initUrn a b i (a + b - i)) = f a := by
  rw [sumRange_eq]
  calc
    _ = ∑ i ∈ range (a + b + 1), if i = a then f a else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = a
      · subst i
        simp [initUrn]
      · simp [initUrn, h]
    _ = _ := by simp [show a < a + b + 1 by omega]

private lemma history (M : UrnMatrix) (s a b n : Nat) (h : isBalanced M s) :
    isHomog (a + b + n * s) (urnHist M a b n) ∧
    totalMass (a + b + n * s) (urnHist M a b n) = risingStep (a + b) s n := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, urnHist, risingStep]
    constructor
    · intro i j hij
      have hn : ¬ (i = a ∧ j = b) := by omega
      simp [initUrn, hn]
    · simpa only [totalMass, one_mul] using initial a b (fun _ => 1)
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, urnHist]
    refine ⟨homog_step M s _ _ h ih.1, ?_⟩
    rw [mass_step M s _ _ h, ih.2, risingStep]

private lemma polya_step (a b n x y : Nat) :
    urnHist polyaUrn a b (n + 1) x y =
      ((x - 1 : Nat) : Int) * urnHist polyaUrn a b n (x - 1) y +
      ((y - 1 : Nat) : Int) * urnHist polyaUrn a b n x (y - 1) := by
  cases x <;> cases y <;> simp [urnHist, urnStep, polyaUrn]

private lemma polya_support (a b n x y : Nat) (h : x < a ∨ y < b) :
    urnHist polyaUrn a b n x y = 0 := by
  induction n generalizing x y with
  | zero =>
    have hn : ¬ (x = a ∧ y = b) := by omega
    simp [urnHist, initUrn, hn]
  | succ n ih =>
    rw [polya_step, ih (x - 1) y (by omega), ih x (y - 1) (by omega)]
    simp

private lemma binom_choose (n k : Nat) : binom n k = (n.choose k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => simp [binom, Nat.choose_succ_succ, ih]

private lemma polya_offsets (a b n i j : Nat) (h : i + j = n) :
    urnHist polyaUrn a b n (a + i) (b + j) =
      binom n i * risingStep a 1 i * risingStep b 1 j := by
  induction n generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi, hj, urnHist, initUrn, binom, risingStep]
  | succ n ih =>
    rw [polya_step]
    cases i with
    | zero =>
      have hj : j = n + 1 := by omega
      subst j
      simp only [Nat.add_zero]
      have hR : ((a - 1 : Nat) : Int) *
          urnHist polyaUrn a b n (a - 1) (b + (n + 1)) = 0 := by
        by_cases ha : a = 0
        · simp [ha]
        · rw [polya_support a b n _ _ (Or.inl (by omega)), mul_zero]
      have hB : b + (n + 1) - 1 = b + n := by omega
      have hh := ih 0 n (by omega)
      simp only [Nat.add_zero] at hh
      rw [hR, hB, hh]
      simp [binom, risingStep]
    | succ i =>
      cases j with
      | zero =>
        have hi : i = n := by omega
        subst i
        simp only [Nat.add_zero]
        have hB : ((b - 1 : Nat) : Int) *
            urnHist polyaUrn a b n (a + (n + 1)) (b - 1) = 0 := by
          by_cases hb : b = 0
          · simp [hb]
          · rw [polya_support a b n _ _ (Or.inr (by omega)), mul_zero]
        have hR : a + (n + 1) - 1 = a + n := by omega
        have hh := ih n 0 (by omega)
        simp only [Nat.add_zero] at hh
        rw [hB, hR, hh]
        simp [binom_choose, risingStep]
      | succ j =>
        have hR : a + (i + 1) - 1 = a + i := by omega
        have hB : b + (j + 1) - 1 = b + j := by omega
        rw [hR, hB, ih i (j + 1) (by omega), ih (i + 1) j (by omega)]
        simp only [binom, risingStep, Nat.mul_one]
        ring

private lemma polya_formula (a b n k : Nat) (hk : k ≤ n) :
    urnHist polyaUrn a b n (a + k) (b + (n - k)) =
      binom n k * risingStep a 1 k * risingStep b 1 (n - k) :=
  polya_offsets a b n k (n - k) (by omega)

private lemma rise_factorial (n : Nat) : risingStep 1 1 n = (n.factorial : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [risingStep, ih, Nat.factorial_succ, Nat.add_comm]

private lemma polya_uniform (n k : Nat) (hk : k ≤ n) :
    urnHist polyaUrn 1 1 n (1 + k) (1 + (n - k)) = risingStep 1 1 n := by
  rw [polya_formula 1 1 n k hk]
  simp only [binom_choose, rise_factorial]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma rise_zero (d n : Nat) : risingStep d 0 n = (d : Int) ^ n := by
  induction n with
  | zero => simp [risingStep]
  | succ n ih => simp [risingStep, ih, pow_succ']

private lemma ehrenfest (a b n : Nat) :
    let d := a + b
    let P := urnHist ehrenfestUrn a b n
    totalMass d P = (d : Int) ^ n ∧
      2 * redMoment d P - (d : Int) * totalMass d P =
        ((d : Int) - 2) ^ n * (2 * (a : Int) - (d : Int)) := by
  let d := a + b
  have hb : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
  have hm (k : Nat) : totalMass d (urnHist ehrenfestUrn a b k) = (d : Int) ^ k := by
    simpa only [d, Nat.mul_zero, Nat.add_zero, rise_zero] using
      (history ehrenfestUrn 0 a b k hb).2
  refine ⟨hm n, ?_⟩
  change 2 * redMoment d (urnHist ehrenfestUrn a b n) -
    (d : Int) * totalMass d (urnHist ehrenfestUrn a b n) =
    ((d : Int) - 2) ^ n * (2 * (a : Int) - (d : Int))
  induction n with
  | zero =>
    rw [hm, pow_zero, pow_zero, mul_one, one_mul]
    have hr : redMoment d (urnHist ehrenfestUrn a b 0) = (a : Int) :=
      initial a b (fun i => (i : Int))
    rw [hr]
  | succ n ih =>
    let P := urnHist ehrenfestUrn a b n
    have hs : totalMass d (urnHist ehrenfestUrn a b (n + 1)) =
        (d : Int) * totalMass d P := mass_step ehrenfestUrn 0 d P hb
    have hr : redMoment d (urnHist ehrenfestUrn a b (n + 1)) =
        ((d : Int) + ((ehrenfestUrn.αp1 : Int) - 1) - (ehrenfestUrn.γ : Int)) *
          redMoment d P + (ehrenfestUrn.γ : Int) * (d : Int) * totalMass d P :=
      moment_step ehrenfestUrn 0 d P hb
    rw [hs, hr, pow_succ']
    change 2 * (((d : Int) + (0 - 1) - 1) * redMoment d P +
      1 * (d : Int) * totalMass d P) - (d : Int) * ((d : Int) * totalMass d P) = _
    linear_combination ((d : Int) - 2) * ih

end OMA.S_mo_163340.ProofHelpers

open OMA.S_mo_163340.ProofHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_163340.main := by
  refine ⟨history, ?_, polya_formula, polya_uniform, ehrenfest, ?_⟩
  · intro M s d P h _
    exact moment_step M s d P h
  · decide
