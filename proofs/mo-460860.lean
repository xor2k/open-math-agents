import OMAStatements.S_mo_460860
import Mathlib

open OMA.S_mo_460860

namespace DoubleQuotient

private abbrev makeRing {R : Type} {a m : R → R → R} {n s : R → R} {z o : R}
    (h : IsConjCommRing R a m n s z o) : CommRing R :=
  @CommRing.ofMinimalAxioms R ⟨a⟩ ⟨m⟩ ⟨n⟩ ⟨z⟩ ⟨o⟩
    h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1

private lemma two {R : Type} [CommRing R] (s : R → R)
    (sn : ∀ x, s (-x) = -s x) (ss : ∀ x, s (s x) = x)
    (a b : R) (h : a * s a + b * s b = 1) :
    IsUnitaryMat (· + ·) (· * ·) s 0 1 2 (su2Mat Neg.neg s a b) ∧
    jarlskog (· * ·) s (su2Mat Neg.neg s a b) 0 1 0 1 =
      -(a * s a * (b * s b)) := by
  have sum (f : Fin 2 → R) : finSumR (· + ·) 0 2 f = f 0 + f 1 := by
    change 0 + f 0 + f 1 = _
    rw [zero_add]
  constructor
  · constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [sum, su2Mat, sn, ss] <;>
      first | (refine Eq.trans ?_ h; ring) | ring
  · norm_num [jarlskog, su2Mat, sn, ss]

private lemma phases {R : Type} [CommRing R] (s : R → R)
    (sm : ∀ x y, s (x * y) = s x * s y) (ss : ∀ x, s (s x) = x)
    (a b A B z w : R) (hz : z * s z = 1) (hw : w * s w = 1)
    (ha : z * a * w = A) (hb : s z * b * w = B) :
    let d : Fin 2 → R := fun i => if i.val = 0 then z else s z
    let e : Fin 2 → R := fun i => if i.val = 0 then w else s w
    IsTorusDiag (· * ·) s 1 2 d ∧ IsTorusDiag (· * ·) s 1 2 e ∧
    ∀ i j, torusAct (· * ·) d e (su2Mat Neg.neg s a b) i j = su2Mat Neg.neg s A B i j := by
  subst A B
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hz
    · rw [ss, mul_comm, hz]
  · intro i
    dsimp only
    split
    · exact hw
    · rw [ss, mul_comm, hw]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [torusAct, su2Mat, sm, ss]

private lemma separate (p q : Int) (d e : Fin 3 → Int × Int)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ∀ i j, torusAct giMul d e u9Mat i j =
      giMul (p * q, 0) (conjMat giConj u9Mat i j)) : False := by
  let _ : Std.Associative giMul := ⟨by
    intros
    ext <;> simp [giMul] <;> ring⟩
  let _ : Std.Commutative giMul := ⟨by
    intros
    ext <;> simp [giMul] <;> ring⟩
  have H :
      giMul (giMul (torusAct giMul d e u9Mat 0 0) (torusAct giMul d e u9Mat 1 1))
        (giMul (u9Mat 0 1) (u9Mat 1 0)) =
      giMul (giMul (torusAct giMul d e u9Mat 0 1) (torusAct giMul d e u9Mat 1 0))
        (giMul (u9Mat 0 0) (u9Mat 1 1)) := by
    unfold torusAct
    ac_rfl
  simp only [h] at H
  have E := congrArg Prod.snd H
  norm_num [conjMat, giMul, giConj, u9Mat] at E
  have hn : (p * q) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hp hq)
  apply hn
  linarith

private lemma weights {R T : Type} (a m : R → R → R) (n : R → R) (z o : R)
    (d : Nat) (w : Fin d → Int) (χ : Int → T → R) (e : T)
    (assoc : ∀ x y t, a (a x y) t = a x (a y t))
    (_comm : ∀ x y, a x y = a y x)
    (zero : ∀ x, a z x = x) (neg : ∀ x, a (n x) x = z)
    (comm : ∀ x y, m x y = m y x) (one : ∀ x, m o x = x)
    (dist : ∀ x y t, m x (a y t) = a (m x y) (m x t))
    (nz : ∀ x y, m x y = z → x = z ∨ y = z)
    (idχ : ∀ i, χ i e = o) (zeroχ : ∀ t, χ 0 t = o)
    (sep : ∀ i, i ≠ 0 → ∃ t, χ i t ≠ o)
    (c : Fin d → Fin d → R) :
    (∀ t u i j, m (m (χ (w i) t) (χ (w j) u)) (c i j) = c i j) ↔
    (∀ i j, w i ≠ 0 ∨ w j ≠ 0 → c i j = z) := by
  let _ : AddGroup R := @AddGroup.ofLeftAxioms R ⟨a⟩ ⟨n⟩ ⟨z⟩ assoc zero neg
  have mz (x : R) : m x z = z := by
    have H := dist x z z
    rw [zero] at H
    exact add_left_cancel (a := m x z) ((show m x z + 0 = m x z from add_zero _).trans H).symm
  have fixed (x y : R) (hx : x ≠ o) (hy : m x y = y) : y = z := by
    have H : m y (a (n o) x) = z := by
      rw [dist, comm y x, hy]
      calc
        a (m y (n o)) y = a (m y (n o)) (m y o) := by rw [comm y o, one]
        _ = z := by rw [← dist, neg, mz]
    refine (nz _ _ H).resolve_right (fun he => hx ?_)
    exact add_left_cancel (a := n o) (he.trans (neg o).symm)
  constructor
  · intro h i j hw
    rcases hw with hi | hj
    · obtain ⟨t, ht⟩ := sep _ hi
      apply fixed _ _ ht
      simpa only [idχ, comm (χ (w i) t) o, one] using h t e i j
    · obtain ⟨u, hu⟩ := sep _ hj
      apply fixed _ _ hu
      simpa only [idχ, one] using h e u i j
  · intro h t u i j
    by_cases hw : w i ≠ 0 ∨ w j ≠ 0
    · rw [h i j hw, mz]
    · push Not at hw
      rw [hw.1, hw.2, zeroχ, zeroχ, one, one]

private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => total f i + f i

private lemma total_eq (f : Nat → Nat) (n : Nat) :
    finSumR (· + ·) 0 n (fun i => f i.val) = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumR, total]
    exact congrArg (· + f n) ih

private lemma lattice (N : Nat) (hN : 0 < N) (lam : Fin N → Nat) (k : Nat) :
    finSumR (· + ·) 0 N lam = N * k ↔
    ∃ c : Fin N → Int,
      c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0 ∧
      ∀ i : Fin N, (lam i : Int) - (k : Int) =
        c i - (if _h : 0 < i.val then
          c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  let f (i : Nat) := if hi : i < N then lam ⟨i, hi⟩ else 0
  have hf (i : Fin N) : f i.val = lam i := dif_pos i.isLt
  have ht : finSumR (· + ·) 0 N lam = total f N := by
    rw [← total_eq]
    simp only [hf]
  let S (i : Nat) : Int := (total f i : Int) - ((i * k : Nat) : Int)
  have s0 : S 0 = 0 := by simp [S, total]
  have step (i : Fin N) : S (i.val + 1) = S i.val + ((lam i : Int) - k) := by
    simp only [S, total, hf, Nat.succ_mul, Nat.cast_add]
    ring
  have last : N - 1 + 1 = N := by omega
  rw [ht, ← Nat.cast_inj (R := Int), ← sub_eq_zero]
  change S N = 0 ↔ _
  constructor
  · intro hs
    refine ⟨fun i => S (i.val + 1), ?_, fun i => ?_⟩
    · exact (congrArg S last).trans hs
    · dsimp only
      rw [step]
      split
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
        omega
      · rw [show i.val = 0 by omega, s0]
        omega
  · rintro ⟨c, hc, h⟩
    have eq (j : Nat) (hj : j < N) : S (j + 1) = c ⟨j, hj⟩ := by
      induction j with
      | zero =>
        rw [step ⟨0, hj⟩, h, s0]
        simp
      | succ j ih =>
        rw [step ⟨j+1, hj⟩, h]
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [ih (by omega)]
        omega
    exact (congrArg S last.symm).trans ((eq _ _).trans hc)

end DoubleQuotient

open DoubleQuotient

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_460860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R a m n s z o h N U hu
    obtain ⟨_, _, _, _, assoc, comm, one, _, _, sm, _, _, _, ss⟩ := h
    let _ : Std.Associative m := ⟨assoc⟩
    let _ : Std.Commutative m := ⟨comm⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d e hd he
      constructor
      · intro i j
        trans m (m (d i) (s (d i))) (m (m (e j) (s (e j))) (modSqMat m s U i j))
        · simp only [modSqMat, torusAct, sm]
          ac_rfl
        · rw [hd i, he j, one, one]
      · intro i k j l
        trans m (m (d i) (s (d i))) (m (m (d k) (s (d k)))
          (m (m (e j) (s (e j))) (m (m (e l) (s (e l))) (jarlskog m s U i k j l))))
        · simp only [jarlskog, torusAct, sm]
          ac_rfl
        · rw [hd i, hd k, he j, he l, one, one, one, one]
    · intro i
      exact (hu.1 i i).trans (if_pos rfl)
    · intro j
      have H := (hu.2 j j).trans (if_pos rfl)
      simpa only [modSqMat, comm (s _) _] using H
    · intro i j
      simp only [modSqMat, conjMat, ss]
      exact comm _ _
    · intro i k j l
      simp only [jarlskog, conjMat, sm]
  · intro R a m n s z o h
    let ⟨_, _, _, _, _, _, _, _, _, sm, sn, _, _, ss⟩ := h
    exact ⟨@two R (makeRing h) s sn ss, @phases R (makeRing h) s sm ss⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    rintro ⟨p, q, d, e, hp, hq, _, _, h⟩
    exact separate p q d e hp hq h
  · refine ⟨@weights, ?_, lattice, ?_⟩
    · intro n
      unfold su2ZeroWeightMult
      constructor
      · rintro ⟨j, _, hj⟩
        split <;> omega
      · intro h
        exact ⟨n / 2, by omega, by split at h <;> omega⟩
    · unfold IsSSYT21
      decide
