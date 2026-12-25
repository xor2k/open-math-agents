import OMAStatements.S_mo_186546
import Mathlib

namespace OMA.S_mo_186546_Helper
open OMA.S_mo_186546

lemma natSum_eq (N : Nat) (g : Nat → Int) : natSum N g = ∑ j ∈ Finset.range N, g j := by
  induction N with
  | zero => rfl
  | succ N ih => rw [natSum, ih, Finset.sum_range_succ]

lemma intRangeSum_eq (B : Nat) (g : Int → Int) :
    intRangeSum B g = ∑ x ∈ Finset.Icc (-(B:Int)) B, g x := by
  unfold intRangeSum
  rw [natSum_eq]
  apply Finset.sum_nbij' (fun j : ℕ => (j:Int) - B) (fun x : ℤ => (x + B).toNat)
  · intro j hj; simp at hj ⊢; omega
  · intro x hx; simp at hx ⊢; omega
  · intro j hj; simp
  · intro x hx; simp at hx ⊢; omega
  · intro j hj; rfl

lemma chi4_mod (n : ℕ) : chi4 n = chi4 (n % 4) := by unfold chi4; rw [Nat.mod_mod]
lemma chi3_mod (n : ℕ) : chi3 n = chi3 (n % 3) := by unfold chi3; rw [Nat.mod_mod]

def chi4Q : QuadChar where
  val := chi4
  val_one := rfl
  val_mul := by
    intro m n
    rw [chi4_mod (m*n), Nat.mul_mod, chi4_mod m, chi4_mod n]
    have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
    have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
    generalize m % 4 = x at *
    generalize n % 4 = y at *
    interval_cases x <;> interval_cases y <;> decide
  val_range := by
    intro n
    rw [chi4_mod]
    have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
    generalize n % 4 = x at *
    interval_cases x <;> decide

def chi3Q : QuadChar where
  val := chi3
  val_one := rfl
  val_mul := by
    intro m n
    rw [chi3_mod (m*n), Nat.mul_mod, chi3_mod m, chi3_mod n]
    have hm := Nat.mod_lt m (show 3 > 0 by norm_num)
    have hn := Nat.mod_lt n (show 3 > 0 by norm_num)
    generalize m % 3 = x at *
    generalize n % 3 = y at *
    interval_cases x <;> interval_cases y <;> decide
  val_range := by
    intro n
    rw [chi3_mod]
    have hn := Nat.mod_lt n (show 3 > 0 by norm_num)
    generalize n % 3 = x at *
    interval_cases x <;> decide

lemma chi4_neg (n : ℕ) (h : chi4 n = -1) : n % 4 = 3 := by
  rw [chi4_mod] at h
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  generalize n % 4 = x at *
  interval_cases x <;> first | rfl | exact absurd h (by decide)

lemma chi3_neg (n : ℕ) (h : chi3 n = -1) : n % 3 = 2 := by
  rw [chi3_mod] at h
  have hn := Nat.mod_lt n (show 3 > 0 by norm_num)
  generalize n % 3 = x at *
  interval_cases x <;> first | rfl | exact absurd h (by decide)

lemma no_sol4 (a b : ℤ) (n : ℕ) (hn : n % 4 = 3) : a*a+b*b ≠ (n:ℤ) := by
  intro h
  have h2 : ((a*a+b*b : ℤ) : ZMod 4) = ((n:ℤ) : ZMod 4) := by rw [h]
  have h3 : ((n:ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod, hn]; rfl
  push_cast at h2; rw [h3] at h2
  generalize (a : ZMod 4) = x at h2; generalize (b : ZMod 4) = y at h2
  revert x y; decide

lemma no_sol3 (a b : ℤ) (n : ℕ) (hn : n % 3 = 2) : a*a+a*b+b*b ≠ (n:ℤ) := by
  intro h
  have h2 : ((a*a+a*b+b*b : ℤ) : ZMod 3) = ((n:ℤ) : ZMod 3) := by rw [h]
  have h3 : ((n:ℕ) : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, hn]; rfl
  push_cast at h2; rw [h3] at h2
  generalize (a : ZMod 3) = x at h2; generalize (b : ZMod 3) = y at h2
  revert x y; decide

lemma gaussPow_rot (a b : ℤ) (m : ℕ) : gaussPow (-b) a m =
    gaussMul (gaussPow 0 1 m).1 (gaussPow 0 1 m).2 (gaussPow a b m).1 (gaussPow a b m).2 := by
  induction m with
  | zero => simp [gaussPow, gaussMul]
  | succ m ih =>
    simp only [gaussPow]
    rw [ih]
    obtain ⟨x1, x2⟩ := gaussPow 0 1 m
    obtain ⟨y1, y2⟩ := gaussPow a b m
    simp only [gaussMul, Prod.mk.injEq]
    constructor <;> ring

lemma eisPow_rot (a b : ℤ) (m : ℕ) : eisPow (-b) (a + b) m =
    eisMul (eisPow 0 1 m).1 (eisPow 0 1 m).2 (eisPow a b m).1 (eisPow a b m).2 := by
  induction m with
  | zero => simp [eisPow, eisMul]
  | succ m ih =>
    simp only [eisPow]
    rw [ih]
    obtain ⟨x1, x2⟩ := eisPow 0 1 m
    obtain ⟨y1, y2⟩ := eisPow a b m
    simp only [eisMul, Prod.mk.injEq]
    constructor <;> ring

lemma gaussPow_add (a b : ℤ) (j l : ℕ) : gaussPow a b (j + l) =
    gaussMul (gaussPow a b j).1 (gaussPow a b j).2 (gaussPow a b l).1 (gaussPow a b l).2 := by
  induction l with
  | zero => simp [gaussPow, gaussMul]
  | succ l ih =>
    rw [← Nat.add_assoc]
    simp only [gaussPow]
    rw [ih]
    obtain ⟨x1, x2⟩ := gaussPow a b j
    obtain ⟨y1, y2⟩ := gaussPow a b l
    simp only [gaussMul, Prod.mk.injEq]
    constructor <;> ring

lemma eisPow_add (a b : ℤ) (j l : ℕ) : eisPow a b (j + l) =
    eisMul (eisPow a b j).1 (eisPow a b j).2 (eisPow a b l).1 (eisPow a b l).2 := by
  induction l with
  | zero => simp [eisPow, eisMul]
  | succ l ih =>
    rw [← Nat.add_assoc]
    simp only [eisPow]
    rw [ih]
    obtain ⟨x1, x2⟩ := eisPow a b j
    obtain ⟨y1, y2⟩ := eisPow a b l
    simp only [eisMul, Prod.mk.injEq]
    constructor <;> ring

lemma gaussPow_mul (a b w : ℤ) (c : ℕ) (h : gaussPow a b c = (w, 0)) (m : ℕ) :
    gaussPow a b (c * m) = (w ^ m, 0) := by
  induction m with
  | zero => simp [gaussPow]
  | succ m ih =>
    rw [Nat.mul_succ, gaussPow_add, ih, h]
    simp [gaussMul, pow_succ]

lemma eisPow_mul (a b w : ℤ) (c : ℕ) (h : eisPow a b c = (w, 0)) (m : ℕ) :
    eisPow a b (c * m) = (w ^ m, 0) := by
  induction m with
  | zero => simp [eisPow]
  | succ m ih =>
    rw [Nat.mul_succ, eisPow_add, ih, h]
    simp [eisMul, pow_succ]

lemma gauss_i_mod (m : ℕ) : gaussPow 0 1 m = gaussPow 0 1 (m % 4) := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [gaussPow_add, gaussPow_mul 0 1 1 4 (by rfl)]
  obtain ⟨x1, x2⟩ := gaussPow 0 1 (m % 4)
  simp [gaussMul]

lemma eis_w_mod (m : ℕ) : eisPow 0 1 m = eisPow 0 1 (m % 6) := by
  conv_lhs => rw [← Nat.mod_add_div m 6]
  rw [eisPow_add, eisPow_mul 0 1 1 6 (by rfl)]
  obtain ⟨x1, x2⟩ := eisPow 0 1 (m % 6)
  simp [eisMul]

lemma eis_bound (a b n : ℤ) (h : a*a+a*b+b*b = n) : -n ≤ a + b ∧ a + b ≤ n := by
  constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b), sq_nonneg (a + b + 1), sq_nonneg (a+b-1)]

noncomputable def T4 (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter (fun p => p.1*p.1+p.2*p.2 = (n:ℤ))

noncomputable def T3 (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter
    (fun p => p.1*p.1+p.1*p.2+p.2*p.2 = (n:ℤ))

lemma theta4_eq (k n : ℕ) (hn : n ≠ 0) :
    theta4 k n = ∑ p ∈ T4 n, (gaussPow p.1 p.2 (k-1)).1 := by
  rw [theta4, if_neg hn, intRangeSum_eq]
  simp_rw [intRangeSum_eq]
  rw [T4, Finset.sum_filter, Finset.sum_product]

lemma theta3_eq (k n : ℕ) (hn : n ≠ 0) :
    theta3 k n = ∑ p ∈ T3 n, (2 * (eisPow p.1 p.2 (k-1)).1 + (eisPow p.1 p.2 (k-1)).2) := by
  rw [theta3, if_neg hn, intRangeSum_eq]
  simp_rw [intRangeSum_eq]
  rw [T3, Finset.sum_filter, Finset.sum_product]

lemma theta4_CM (k : ℕ) : HasCMBy chi4 (theta4 k) := by
  refine ⟨by simp [theta4], fun n hn => ?_⟩
  have h3 := chi4_neg n hn
  rw [theta4_eq k n (by omega)]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [T4, Finset.mem_filter] at hp
  exact absurd hp.2 (no_sol4 _ _ n h3)

lemma theta3_CM (k : ℕ) : HasCMBy chi3 (theta3 k) := by
  refine ⟨by simp [theta3], fun n hn => ?_⟩
  have h3 := chi3_neg n hn
  rw [theta3_eq k n (by omega)]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [T3, Finset.mem_filter] at hp
  exact absurd hp.2 (no_sol3 _ _ n h3)

lemma theta4_zero (k n : ℕ) (hk : (k-1)%4 ≠ 0) : theta4 k n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [theta4]
  rw [theta4_eq k n (by omega)]
  set m := k - 1
  have inv : ∀ f : ℤ×ℤ → ℤ, ∑ p ∈ T4 n, f p = ∑ p ∈ T4 n, f (-p.2, p.1) := by
    intro f
    apply Finset.sum_nbij' (fun p : ℤ×ℤ => (p.2, -p.1)) (fun p : ℤ×ℤ => (-p.2, p.1))
    · rintro ⟨a, b⟩ hp
      simp only [T4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by linear_combination h5⟩
    · rintro ⟨a, b⟩ hp
      simp only [T4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by linear_combination h5⟩
    · rintro ⟨a, b⟩ _; simp
    · rintro ⟨a, b⟩ _; simp
    · rintro ⟨a, b⟩ _; simp
  have e1 := inv (fun p => (gaussPow p.1 p.2 m).1)
  have e2 := inv (fun p => (gaussPow p.1 p.2 m).2)
  simp only [gaussPow_rot, gaussMul] at e1 e2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e2
  rw [gauss_i_mod] at e1 e2
  have : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases this with h|h|h <;> rw [h] at e1 e2 <;> simp [gaussPow, gaussMul] at e1 e2 <;> linarith

lemma theta3_zero (k n : ℕ) (hk : (k-1)%6 ≠ 0) : theta3 k n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [theta3]
  rw [theta3_eq k n (by omega)]
  set m := k - 1
  have inv : ∀ f : ℤ×ℤ → ℤ, ∑ p ∈ T3 n, f p = ∑ p ∈ T3 n, f (-p.2, p.1 + p.2) := by
    intro f
    apply Finset.sum_nbij' (fun p : ℤ×ℤ => (p.1 + p.2, -p.1)) (fun p : ℤ×ℤ => (-p.2, p.1 + p.2))
    · rintro ⟨a, b⟩ hp
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      have := eis_bound a b n h5
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by linear_combination h5⟩
    · rintro ⟨a, b⟩ hp
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      have := eis_bound a b n h5
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by linear_combination h5⟩
    · rintro ⟨a, b⟩ _; simp
    · rintro ⟨a, b⟩ _; simp
    · rintro ⟨a, b⟩ _; simp
  have e1 := inv (fun p => (eisPow p.1 p.2 m).1)
  have e2 := inv (fun p => (eisPow p.1 p.2 m).2)
  simp only [eisPow_rot, eisMul] at e1 e2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at e2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [eis_w_mod] at e1 e2
  have : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases this with h|h|h|h|h <;> rw [h] at e1 e2 <;> simp [eisPow, eisMul] at e1 e2 <;> linarith

lemma theta4_one (m : ℕ) : theta4 (4*m+1) 1 = 4 := by
  have h1 : gaussPow 1 0 (4*m) = (1,0) := by simpa using gaussPow_mul 1 0 1 4 (by rfl) m
  have h2 : gaussPow (-1) 0 (4*m) = (1,0) := by simpa using gaussPow_mul (-1) 0 1 4 (by rfl) m
  have h3 : gaussPow 0 1 (4*m) = (1,0) := by simpa using gaussPow_mul 0 1 1 4 (by rfl) m
  have h4 : gaussPow 0 (-1) (4*m) = (1,0) := by simpa using gaussPow_mul 0 (-1) 1 4 (by rfl) m
  simp [theta4, intRangeSum, natSum, h1, h2, h3, h4]

lemma theta3_one (m : ℕ) : theta3 (6*m+1) 1 = 12 := by
  have h1 : eisPow 1 0 (6*m) = (1,0) := by simpa using eisPow_mul 1 0 1 6 (by rfl) m
  have h2 : eisPow (-1) 0 (6*m) = (1,0) := by simpa using eisPow_mul (-1) 0 1 6 (by rfl) m
  have h3 : eisPow 0 1 (6*m) = (1,0) := by simpa using eisPow_mul 0 1 1 6 (by rfl) m
  have h4 : eisPow 0 (-1) (6*m) = (1,0) := by simpa using eisPow_mul 0 (-1) 1 6 (by rfl) m
  have h5 : eisPow 1 (-1) (6*m) = (1,0) := by simpa using eisPow_mul 1 (-1) 1 6 (by rfl) m
  have h6 : eisPow (-1) 1 (6*m) = (1,0) := by simpa using eisPow_mul (-1) 1 1 6 (by rfl) m
  simp [theta3, intRangeSum, natSum, h1, h2, h3, h4, h5, h6]

lemma theta3_three (m : ℕ) : theta3 (12*m+1) 3 = 12 * 729 ^ m := by
  have h1 : eisPow 1 1 (12*m) = (729^m,0) := eisPow_mul 1 1 729 12 (by rfl) m
  have h2 : eisPow (-1) (-1) (12*m) = (729^m,0) := eisPow_mul _ _ 729 12 (by rfl) m
  have h3 : eisPow 2 (-1) (12*m) = (729^m,0) := eisPow_mul _ _ 729 12 (by rfl) m
  have h4 : eisPow (-2) 1 (12*m) = (729^m,0) := eisPow_mul _ _ 729 12 (by rfl) m
  have h5 : eisPow 1 (-2) (12*m) = (729^m,0) := eisPow_mul _ _ 729 12 (by rfl) m
  have h6 : eisPow (-1) 2 (12*m) = (729^m,0) := eisPow_mul _ _ 729 12 (by rfl) m
  simp [theta3, intRangeSum, natSum, h1, h2, h3, h4, h5, h6]
  ring

lemma countPred_add (P : ℕ → Bool) (a k : ℕ) :
    countPred (a + k) P = countPred a P + countPred k (fun n => P (a + n)) := by
  induction k with
  | zero => simp [countPred]
  | succ k ih =>
    rw [← Nat.add_assoc, countPred, countPred, ih]
    simp only [Nat.add_assoc]

lemma countPred_period (P : ℕ → Bool) (p : ℕ) (hp : ∀ n, P (n + p) = P n) (t : ℕ) :
    countPred (p*t) P = t * countPred p P := by
  have hP : ∀ t n, P (p*t + n) = P n := by
    intro t; induction t with
    | zero => simp
    | succ t ih => intro n; rw [show p*(t+1)+n = (p*t+n)+p by ring, hp, ih]
  induction t with
  | zero => simp [countPred]
  | succ t ih => rw [Nat.mul_succ, countPred_add, ih]; simp only [hP]; ring

lemma counts (t : ℕ) : countPred (4 * t) supp4 = 3 * t ∧
      countPred (3 * t) supp3 = 2 * t ∧
      countPred (12 * t) suppBoth = 6 * t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countPred_period supp4 4 ?_ t]
    · have : countPred 4 supp4 = 3 := by decide
      rw [this]; ring
    · intro n; unfold supp4; rw [chi4_mod (n+4), chi4_mod n, Nat.add_mod_right]
  · rw [countPred_period supp3 3 ?_ t]
    · have : countPred 3 supp3 = 2 := by decide
      rw [this]; ring
    · intro n; unfold supp3; rw [chi3_mod (n+3), chi3_mod n, Nat.add_mod_right]
  · rw [countPred_period suppBoth 12 ?_ t]
    · have : countPred 12 suppBoth = 6 := by decide
      rw [this]; ring
    · intro n; unfold suppBoth supp4 supp3
      rw [chi4_mod (n+12), chi4_mod n, chi3_mod (n+12), chi3_mod n,
        show (n+12)%4 = n%4 by omega, show (n+12)%3 = n%3 by omega]

lemma oldform_indep (r : Nat) (d : Fin r → Nat) (f : QSeries)
      (hd : ∀ i : Fin r, 0 < d i)
      (hmono : ∀ i j : Fin r, i.val < j.val → d i < d j)
      (h1 : f 1 ≠ 0) (c : Fin r → Int)
      (hc : ∀ n : Nat, linComb r c (fun i => oldformShift (d i) f) n = 0) :
      ∀ i : Fin r, c i = 0 := by
  have key : ∀ k, ∀ i : Fin r, i.val < k → c i = 0 := by
    intro k
    induction k with
    | zero => intro i h; omega
    | succ k ih =>
      intro i hik
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
      · exact ih i h
      have e := hc (d i)
      unfold linComb at e
      rw [natSum_eq, Finset.sum_eq_single i.val] at e
      · rw [dif_pos i.isLt] at e
        simp only [Fin.eta, oldformShift, dvd_refl, if_true, Nat.div_self (hd i)] at e
        rcases mul_eq_zero.mp e with h' | h'
        · exact h'
        · exact absurd h' h1
      · intro j _ hji
        split_ifs with hjr
        · rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [ih ⟨j, hjr⟩ (by simp; omega)]; ring
          · have := hmono i ⟨j, hjr⟩ hgt
            simp only [oldformShift]
            rw [if_neg]
            · ring
            · intro hdvd; have := Nat.le_of_dvd (hd i) hdvd; omega
        · rfl
      · intro hh; simp at hh
  intro i; exact key (i.val + 1) i (by omega)

end OMA.S_mo_186546_Helper

open OMA.S_mo_186546 OMA.S_mo_186546_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_186546.main := by
  refine ⟨⟨chi4Q, rfl⟩, ⟨chi3Q, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, counts⟩
  · intro χ f
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun n hn => ?_⟩
      unfold twistOp
      rcases χ.val_range n with h1 | h1 | h1
      · rw [h n h1]; ring
      · exact absurd h1 hn
      · rw [h1]; ring
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun n hn => ?_⟩
      have := h n (by rw [hn]; norm_num)
      unfold twistOp at this
      rw [hn] at this
      linarith
  · rintro χ f g c₁ c₂ ⟨hf0, hf⟩ ⟨hg0, hg⟩
    exact ⟨by simp [hf0, hg0], fun n hn => by simp [hf n hn, hg n hn]⟩
  · intro k; exact ⟨theta4_CM k, theta3_CM k⟩
  · intro k n hk; exact theta4_zero k n hk
  · intro k n hk; exact theta3_zero k n hk
  · intro m; exact ⟨theta4_one m, theta3_one m⟩
  · intro m c₁ c₂ H
    have e1 := H 1
    have e3 := H 3
    have a1 : theta4 (12*m+1) 1 = 4 := by
      rw [show 12*m+1 = 4*(3*m)+1 by ring]; exact theta4_one _
    have a2 : theta3 (12*m+1) 1 = 12 := by
      rw [show 12*m+1 = 6*(2*m)+1 by ring]; exact theta3_one _
    have a3 : theta4 (12*m+1) 3 = 0 := (theta4_CM _).2 3 (by decide)
    rw [a1, a2] at e1
    rw [a3, theta3_three] at e3
    have hpos : (0:ℤ) < 729 ^ m := by positivity
    have hc2 : c₂ = 0 := by
      have : c₂ * (12 * 729 ^ m) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    subst hc2
    exact ⟨by linarith, rfl⟩
  · rintro χ d f hd hχ ⟨h0, h⟩
    refine ⟨by simp [oldformShift, h0], fun n hn => ?_⟩
    unfold oldformShift
    split_ifs with hdn
    · obtain ⟨q, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left q hd]
      apply h
      rw [χ.val_mul, hχ, one_mul] at hn
      exact hn
    · rfl
  · intro r d f hd hmono _ h1 c hc
    exact oldform_indep r d f hd hmono h1 c hc
