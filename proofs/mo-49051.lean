import OMAStatements.S_mo_49051
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_49051

namespace Quantum

variable {R : Type} [CommRing R] {v w : R}

private lemma zp (h : v * w = 1) (a b : Int) :
    zpow v w (a + b) = zpow v w a * zpow v w b := by
  let u : Rˣ := ⟨v, w, h, mul_comm w v |>.trans h⟩
  have e (k : Int) : zpow v w k = ↑(u ^ k) := by
    cases k with
    | ofNat n =>
      change v ^ n = ↑(u ^ (n : Int))
      rw [zpow_natCast]
      rfl
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      rfl
  rw [e, e, e, zpow_add, Units.val_mul]

private lemma zn (v w : R) (n : Nat) : zpow v w (-(n : Int)) = w ^ n := by
  cases n with
  | zero => change v ^ 0 = w ^ 0; simp
  | succ n => rfl

private lemma splitSum (a b : Nat) (f : Nat → R) :
    finSum (a + b) f = finSum a f + finSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [finSum]
  | succ b ih =>
    rw [← Nat.add_assoc, finSum, ih, finSum, add_assoc]

private lemma mulSum (c : R) (n : Nat) (f : Nat → R) :
    c * finSum n f = finSum n (fun j => c * f j) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, finSum, mul_add, ih]

private lemma qadd (h : v * w = 1) (a b : Nat) :
    qInt v w (a + b) = v ^ b * qInt v w a + w ^ a * qInt v w b := by
  have ep : v ^ b = zpow v w (b : Int) := rfl
  unfold qInt
  rw [splitSum, ep, ← zn v w, mulSum, mulSum]
  congr 1 <;> apply congrArg (finSum _) <;> funext j <;>
    rw [← zp h] <;> apply congrArg (zpow v w) <;> omega

private lemma qzero (v w : R) : qInt v w 0 = 0 := rfl

private lemma qone (v w : R) : qInt v w 1 = 1 := by
  change 0 + v ^ 0 = 1
  simp

private lemma right (h : v * w = 1) (n : Nat) :
    qInt v w (n + 1) = v * qInt v w n + w ^ n := by
  rw [qadd h, qone, mul_one, pow_one]

private lemma left (h : v * w = 1) (n : Nat) :
    qInt v w (n + 1) = v ^ n + w * qInt v w n := by
  rw [Nat.add_comm, qadd h, qone, mul_one, pow_one]

private lemma telescope (h : v * w = 1) (n : Nat) :
    (v - w) * qInt v w n = zpow v w (n : Int) - zpow v w (-(n : Int)) := by
  rw [zn]
  change _ = v ^ n - w ^ n
  have e := (right h n).symm.trans (left h n)
  rw [sub_mul, sub_eq_sub_iff_add_eq_add]
  exact e

private lemma bar (h : v * w = 1) (n : Nat) : qInt w v n = qInt v w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [right ((mul_comm w v).trans h), left h, ih, add_comm]

private lemma zunit (k : Int) : zpow (1 : R) 1 k = 1 := by
  cases k <;> simp [zpow]

private lemma classical (n : Nat) : qInt (1 : R) 1 n = (n : R) := by
  induction n with
  | zero => simp [qzero]
  | succ n ih => simp [right (one_mul (1 : R)), ih]

private lemma cg (h : v * w = 1) (m n : Nat) (hn : n ≤ m) :
    qInt v w m * qInt v w n =
      finSum n (fun j => qInt v w (m + n - 1 - 2 * j)) := by
  induction n generalizing m with
  | zero => simp [qzero, finSum]
  | succ n ih =>
    obtain _ | m := m
    · omega
    have e : qInt v w (m + 1) * qInt v w (n + 1) =
        qInt v w (m + (n + 1)) + qInt v w m * qInt v w n := by
      rw [right h m, qadd h m (n + 1), left h n, pow_succ]
      simp only [mul_add, add_mul, ← mul_assoc]
      have hv : v * qInt v w m * w = qInt v w m := by
        rw [mul_right_comm, h, one_mul]
      rw [hv]
      ring
    rw [e, ih m (by omega), Nat.add_comm n 1, splitSum 1 n]
    congr 1
    · rw [finSum, finSum, zero_add]
      apply congrArg (qInt v w)
      omega
    · apply congrArg (finSum n)
      funext j
      apply congrArg (qInt v w)
      omega

private lemma doubleSum (m : Nat) (f : Nat → R) :
    finSum (2 * m) f = finSum m (fun j => f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, finSum, finSum, ih, finSum, add_assoc]

private lemma half (h : v * w = 1) (m : Nat) :
    qInt v w 2 * qHalf v w m = qInt v w (2 * m) := by
  have two : qInt v w 2 = zpow v w 1 + zpow v w (-1) := by
    change qInt v w (1 + 1) = v ^ 1 + w ^ 1
    rw [right h, qone, mul_one, pow_one, pow_one]
  rw [two, qHalf, mulSum, qInt, doubleSum]
  apply congrArg (finSum m)
  funext j
  rw [add_mul, ← zp h, ← zp h]
  congr 1 <;> apply congrArg (zpow v w) <;> omega

private lemma aNum (v w : R) (a b : Nat) :
    weylNum rootA2 v w a b =
    qInt v w (a + 1) * qInt v w (b + 1) * qInt v w (a + b + 2) := by
  have e1 : domPair rootA2 a b (1, 0) = a + 1 := by
    norm_num [domPair, rootA2, rootPair, twoRho, List.foldl] <;> omega
  have e2 : domPair rootA2 a b (0, 1) = b + 1 := by
    norm_num [domPair, rootA2, rootPair, twoRho, List.foldl] <;> omega
  have e3 : domPair rootA2 a b (1, 1) = a + b + 2 := by
    norm_num [domPair, rootA2, rootPair, twoRho, List.foldl] <;> omega
  let f := fun r => qInt v w (domPair rootA2 a b r)
  change f (1, 0) * (f (0, 1) * (f (1, 1) * 1)) = _
  simp only [f, e1, e2, e3, mul_one, mul_assoc]

private lemma aDim (h : v * w = 1) (a b : Nat) :
    qInt v w 2 * qDimA2 v w a b =
    qInt v w (a + 1) * qInt v w (b + 1) * qInt v w (a + b + 2) := by
  have ev (n : Nat) (hn : n % 2 = 0) :
      qInt v w 2 * qHalf v w (n / 2) = qInt v w n := by
    rw [half h, show 2 * (n / 2) = n by omega]
  unfold qDimA2
  split
  · rw [← mul_assoc, ← mul_assoc, ev _ (by assumption)]
  · split
    · rw [← mul_assoc, mul_left_comm, ev _ (by assumption)]
    · rw [mul_left_comm, ev _ (by omega)]

private lemma cancel (h : v * w = 1) (N : Nat) {x y : R}
    (e : v ^ N * x = v ^ N * y) : x = y := by
  have hw : w ^ N * v ^ N = 1 := by rw [← mul_pow, mul_comm, h, one_pow]
  simpa only [← mul_assoc, hw, one_mul] using congrArg (w ^ N * ·) e

private lemma distribute (v : R) (n : Nat) (x y : R) :
    v ^ n * (x + y) = v ^ n * x + v ^ n * y := mul_add _ _ _

private lemma shift (h : v * w = 1) (a : Nat) (b : Int) :
    v ^ a * zpow v w b = zpow v w ((a : Int) + b) := (zp h (a : Int) b).symm

set_option maxHeartbeats 2400000 in
private lemma B2Spinor (h : v * w = 1) :
    weylDen rootB2 v w * qDimB2Spinor v w = weylNum rootB2 v w 1 0 := by
  let q := qInt v w
  have core : q 3 * qDimB2Spinor v w = q 2 * q 6 := by
    apply cancel h 6
    calc
      _ = (v ^ 2 * q 3) * (v ^ 4 * qDimB2Spinor v w) := by ring
      _ = (v ^ 1 * q 2) * (v ^ 5 * q 6) := by
        simp only [q, qInt, finSum, qDimB2Spinor, distribute, shift h]
        simp [zpow] <;> ring
      _ = _ := by ring
  change q 1 * (q 2 * (q 3 * (q 4 * 1))) * qDimB2Spinor v w =
    q 2 * (q 2 * (q 4 * (q 6 * 1)))
  have q1 : q 1 = 1 := qone v w
  rw [q1]
  calc
    _ = q 2 * q 4 * (q 3 * qDimB2Spinor v w) := by ring
    _ = q 2 * q 4 * (q 2 * q 6) := by rw [core]
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma B2Vector (h : v * w = 1) :
    weylDen rootB2 v w * qDimB2Vector v w = weylNum rootB2 v w 0 1 := by
  let q := qInt v w
  have core : q 2 * q 3 * qDimB2Vector v w = q 5 * q 6 := by
    apply cancel h 9
    calc
      _ = (v ^ 1 * q 2) * (v ^ 2 * q 3) * (v ^ 6 * qDimB2Vector v w) := by ring
      _ = (v ^ 4 * q 5) * (v ^ 5 * q 6) := by
        simp only [q, qInt, finSum, qDimB2Vector, distribute, shift h]
        simp [zpow] <;> ring
      _ = _ := by ring
  change q 1 * (q 2 * (q 3 * (q 4 * 1))) * qDimB2Vector v w =
    q 1 * (q 4 * (q 5 * (q 6 * 1)))
  have q1 : q 1 = 1 := qone v w
  rw [q1]
  calc
    _ = q 4 * (q 2 * q 3 * qDimB2Vector v w) := by ring
    _ = q 4 * (q 5 * q 6) := by rw [core]
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma B2Adjoint (h : v * w = 1) :
    weylDen rootB2 v w * qDimB2Adjoint v w = weylNum rootB2 v w 2 0 := by
  let q := qInt v w
  have core : q 4 * qDimB2Adjoint v w = q 5 * q 8 := by
    apply cancel h 11
    calc
      _ = (v ^ 3 * q 4) * (v ^ 8 * qDimB2Adjoint v w) := by ring
      _ = (v ^ 4 * q 5) * (v ^ 7 * q 8) := by
        simp only [q, qInt, finSum, qDimB2Adjoint, distribute, shift h]
        simp [zpow] <;> ring
      _ = _ := by ring
  change q 1 * (q 2 * (q 3 * (q 4 * 1))) * qDimB2Adjoint v w =
    q 3 * (q 2 * (q 5 * (q 8 * 1)))
  have q1 : q 1 = 1 := qone v w
  rw [q1]
  calc
    _ = q 3 * q 2 * (q 4 * qDimB2Adjoint v w) := by ring
    _ = q 3 * q 2 * (q 5 * q 8) := by rw [core]
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma G2Fund (h : v * w = 1) :
    weylDen rootG2 v w * qDimG2Fund v w = weylNum rootG2 v w 1 0 := by
  let q := qInt v w
  have core : q 4 * q 6 * qDimG2Fund v w = q 2 * q 7 * q 12 := by
    apply cancel h 18
    calc
      _ = (v ^ 3 * q 4) * (v ^ 5 * q 6) * (v ^ 10 * qDimG2Fund v w) := by ring
      _ = (v ^ 1 * q 2) * (v ^ 6 * q 7) * (v ^ 11 * q 12) := by
        simp only [q, qInt, finSum, qDimG2Fund, distribute, shift h]
        simp [zpow] <;> ring
      _ = _ := by ring
  change q 1 * (q 3 * (q 4 * (q 5 * (q 6 * (q 9 * 1))))) * qDimG2Fund v w =
    q 2 * (q 3 * (q 5 * (q 7 * (q 9 * (q 12 * 1)))))
  have q1 : q 1 = 1 := qone v w
  rw [q1]
  calc
    _ = q 3 * q 5 * q 9 * (q 4 * q 6 * qDimG2Fund v w) := by ring
    _ = q 3 * q 5 * q 9 * (q 2 * q 7 * q 12) := by rw [core]
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma G2Adjoint (h : v * w = 1) :
    weylDen rootG2 v w * qDimG2Adjoint v w = weylNum rootG2 v w 0 1 := by
  let q := qInt v w
  have core : q 3 * q 4 * q 5 * qDimG2Adjoint v w = q 7 * q 8 * q 15 := by
    apply cancel h 27
    calc
      _ = (v ^ 2 * q 3) * (v ^ 3 * q 4) * (v ^ 4 * q 5) * (v ^ 18 * qDimG2Adjoint v w) := by ring
      _ = (v ^ 6 * q 7) * (v ^ 7 * q 8) * (v ^ 14 * q 15) := by
        simp only [q, qInt, finSum, qDimG2Adjoint, distribute, shift h]
        simp [zpow] <;> ring
      _ = _ := by ring
  change q 1 * (q 3 * (q 4 * (q 5 * (q 6 * (q 9 * 1))))) * qDimG2Adjoint v w =
    q 1 * (q 6 * (q 7 * (q 8 * (q 9 * (q 15 * 1)))))
  have q1 : q 1 = 1 := qone v w
  rw [q1]
  calc
    _ = q 6 * q 9 * (q 3 * q 4 * q 5 * qDimG2Adjoint v w) := by ring
    _ = q 6 * q 9 * (q 7 * q 8 * q 15) := by rw [core]
    _ = _ := by ring

end Quantum

open Quantum

theorem OMA.solution : type_of% @OMA.S_mo_49051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v w h
    exact ⟨telescope h, Quantum.classical, bar h, cg h⟩
  · intro R _ v w h a b
    constructor
    · have den : weylDen rootA2 v w = qInt v w 2 := by
        change qInt v w 1 * (qInt v w 1 * (qInt v w 2 * 1)) = _
        rw [qone, one_mul, one_mul, mul_one]
      rw [den, aNum, aDim h]
    · simpa only [Quantum.classical, Nat.cast_ofNat, Nat.cast_mul] using
        aDim (one_mul (1 : R)) a b
  · intro R _ v w h
    refine ⟨B2Spinor h, ?_, B2Vector h, ?_, B2Adjoint h, ?_⟩
    all_goals norm_num [qDimB2Spinor, qDimB2Vector, qDimB2Adjoint, zunit]
  · intro R _ v w h
    refine ⟨G2Fund h, ?_, G2Adjoint h, ?_⟩
    all_goals norm_num [qDimG2Fund, qDimG2Adjoint, zunit]
