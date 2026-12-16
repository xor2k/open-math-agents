import OMAStatements.S_mo_464660
import Mathlib.Tactic.Ring

namespace Hirzebruch

open OMA.S_mo_464660

private lemma regularInf (s : Int) (p : PolyT) (hs : s ≤ 0) :
    IsRegInf (laurMono s p) := by
  intro k hk
  exact if_neg (by omega : k ≠ s)

private lemma regularZero (s : Int) (p : PolyT) (hs : 0 ≤ s) :
    IsReg0 (laurMono s p) := by
  intro k hk
  exact if_neg (by omega : k ≠ s)

private lemma factorization (z w t : Int) (h : z * w = 1) :
    mat2IntDet (glueEval z w t) = 1 ∧
    mat2IntDet (birkhoffCEval w t) = t ∧
    mat2IntDet (birkhoffAEval z t) = t ∧
    mat2IntMul (glueEval z w t) (birkhoffCEval w t) = birkhoffAEval z t := by
  have hs : z * z * (w * w) = 1 := by
    calc
      _ = (z * w) * (z * w) := by ring
      _ = 1 := by rw [h, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mat2IntDet, glueEval, mul_comm (w * w) (z * z)] using hs
  · simp [mat2IntDet, birkhoffCEval]
  · simp [mat2IntDet, birkhoffAEval]
  · simp [mat2IntMul, glueEval, birkhoffCEval, birkhoffAEval, hs, mul_comm t]

private lemma torsion : InCechImage (vec3MulT omegaVec) := by
  let v : Vec3 := (laurZero, laurZero, laurMono 0 (polyConst (-1)))
  refine ⟨v, v, ⟨fun _ _ => rfl, fun _ _ => rfl, regularZero 0 _ le_rfl⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, regularInf 0 _ le_rfl⟩, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k d
    simp only [v, cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, laurSub,
      laurAdd, laurShiftZ, laurMulT, laurMono, sub_eq_zero]
    split <;> rcases d with _ | _ | _ | d <;> rfl
  · funext k d
    simp only [v, cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, laurSub,
      laurAdd, laurShiftZ, laurMulT, laurScale, laurMono, sub_eq_zero]
    split <;> rcases d with _ | _ | d <;> rfl
  · funext k d
    simp only [cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, laurSub,
      polySub, sub_self, laurMulT, laurZero, polyZero]
    cases d <;> rfl

private lemma nonzero (n : Int) (hn : n ≠ 0) :
    ¬ InCechImage (vec3Scale n omegaVec) := by
  rintro ⟨p, q, hp, hq, he⟩
  have h := congrArg (fun v : Vec3 => v.2.1 (-2) 0) he
  change p.2.1 (-2) 0 - (q.2.1 2 0 + 2 * 0) = n * 2 at h
  rw [hp.2.1 (-2) (by decide), hq.2.1 2 (by decide)] at h
  unfold polyZero at h
  omega

private lemma first_zero (m : Nat) : h1HirzPluricanon 0 m = 0 := by
  unfold h1HirzPluricanon
  have hz (j : Nat) :
      h1P1 (Int.ofNat ((m - 1) * (2 + 0)) - Int.ofNat (j * 0)) = 0 := by
    simp only [h1P1, Nat.mul_zero, Int.ofNat_eq_natCast]
    split <;> omega
  generalize 2 * m - 2 = n
  induction n with
  | zero => exact hz 0
  | succ n ih => rw [sumNat, ih, hz, Nat.add_zero]

private lemma first_four (m : Nat) (hm : 2 ≤ m) :
    2 * m - 3 ≤ h1HirzPluricanon 4 m ∧ 1 ≤ h1HirzPluricanon 4 m := by
  have last (n : Nat) (f : Nat → Nat) : f n ≤ sumNat n f := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => exact Nat.le_add_left _ _
  have bound : 2 * m - 3 ≤ h1HirzPluricanon 4 m := by
    unfold h1HirzPluricanon
    refine le_trans ?_ (last _ _)
    simp only [h1P1, Int.ofNat_eq_natCast]
    split <;> omega
  exact ⟨bound, by omega⟩

private lemma line_chi (d : Int) :
    (h0P1 d : Int) - (h1P1 d : Int) = d + 1 := by
  unfold h0P1 h1P1
  split <;> split <;> omega

private lemma sum_chi (a b : Int) (n : Nat) :
    2 * ((sumNat n (fun j => h0P1 (a - j * b)) : Int) -
      (sumNat n (fun j => h1P1 (a - j * b)) : Int)) =
    (n + 1 : Int) * (2 * (a + 1) - n * b) := by
  induction n with
  | zero =>
    simp only [sumNat, line_chi, Int.natCast_zero]
    ring
  | succ n ih =>
    simp only [sumNat, Int.natCast_add, Int.natCast_one]
    rw [add_sub_add_comm, line_chi, mul_add, ih]
    ring

private lemma surface_chi (e m : Nat) (hm : 1 ≤ m) :
    Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
      Int.ofNat ((2 * m - 1) * (2 * m - 1)) := by
  have h := sum_chi ((↑(m - 1 : Nat) : Int) * (2 + e)) e (2 * m - 2)
  have hlen : (↑(2 * m - 2 : Nat) : Int) = 2 * ↑(m - 1 : Nat) := by omega
  have hside : (↑(2 * m - 1 : Nat) : Int) = 2 * ↑(m - 1 : Nat) + 1 := by omega
  have hval : ((↑(2 * m - 2 : Nat) : Int) + 1) *
      (2 * (↑(m - 1 : Nat) * (2 + (e : Int)) + 1) - ↑(2 * m - 2 : Nat) * e) =
      2 * ((↑(2 * m - 1 : Nat) : Int) * ↑(2 * m - 1 : Nat)) := by
    rw [hlen, hside]
    ring
  rw [hval] at h
  simp only [h2HirzPluricanon, h1HirzPluricanon, Int.ofNat_eq_natCast,
    Int.natCast_mul, Int.natCast_add, show ((2 : Nat) : Int) = 2 by rfl]
  omega

private lemma jump (i m : Nat) (hm : 2 ≤ m) :
    kunnethJumpDim i 0 m < kunnethJumpDim i 4 m := by
  have h0 := first_zero m
  have h4 := (first_four m hm).2
  have c0 := surface_chi 0 m (by omega)
  have c4 := surface_chi 4 m (by omega)
  simp only [Int.ofNat_eq_natCast] at c0 c4
  have hle : h2HirzPluricanon 0 m ≤ h2HirzPluricanon 4 m := by omega
  have hmul := Nat.mul_le_mul_left (i - 2) hle
  unfold kunnethJumpDim
  split <;> omega

end Hirzebruch

open Hirzebruch OMA.S_mo_464660

theorem OMA.solution : type_of% @OMA.S_mo_464660.main := by
  refine ⟨⟨?_, ?_, ?_, factorization⟩, ⟨torsion, nonzero⟩,
    fun m _ => first_zero m, first_four, ?_, surface_chi, fun i m _ => jump i m⟩
  · exact ⟨regularInf 0 _ le_rfl, fun _ _ => rfl,
      regularInf (-2) _ (by decide), regularInf 0 _ le_rfl⟩
  · exact ⟨fun _ _ => rfl, regularZero 0 _ le_rfl,
      regularZero 0 _ le_rfl, regularZero 2 _ (by decide)⟩
  · intro k
    simp only [glueE, laurMono, polyEvalZero]
    split <;> rfl
  · rfl
