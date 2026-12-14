import OMAStatements.S_mo_118124
import Mathlib.Tactic

open OMA.S_mo_118124
namespace Twist

lemma transport {G : Type} {p : Elem2Grp G} (A : BigradedCommAlg p)
    {i j k l : G} (a : Int) (x : A.carrier i j) (h : j = l) (e : i = k) :
    A.smul a (Eq.rec (Eq.rec x h) e : A.carrier k l) =
    Eq.rec (Eq.rec (A.smul a x) h) e := by
  cases h
  cases e
  rfl

lemma scaleSum {n : Nat} (f : Fin n → Int) (a : Int) :
    intSum (fun k => f k * a) = intSum f * a := by
  suffices ∀ k (h : k ≤ n), intSumAux k n h (fun i => f i * a) =
      intSumAux k n h f * a from this n le_rfl
  intro k
  induction k with
  | zero => simp [intSumAux]
  | succ k ih => intro h; rw [intSumAux, intSumAux, ih, add_mul]

def Q (i j : Fin 3) := matMul (quatL i) (quatR j)

lemma qp (g : Mat 3) (i j k l : Fin 3) (r c : Fin 4) :
    matMul (banicaBichonGen g i j) (banicaBichonGen g k l) r c =
    g i j * g k l * matMul (Q i j) (Q k l) r c := by
  simp only [banicaBichonGen, matMul, matSmul, Q, intSum, intSumAux]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma qc : ∀ i j k l : Fin 3, ∀ r c : Fin 4,
    matMul (Q i j) (Q k l) r c =
      (if i = k then 1 else -1) * (if j = l then 1 else -1) *
        matMul (Q k l) (Q i j) r c := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    intro r c <;> fin_cases r <;> fin_cases c <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma qo : ∀ i j k : Fin 3, ∀ r c : Fin 4,
    matMul (Q i k) (Q j k) r c = -matMul (quatL i) (quatL j) r c ∧
    matMul (Q k i) (Q k j) r c = -matMul (quatR i) (quatR j) r c ∧
    -matMul (quatL i) (quatL i) r c = matId 4 r c ∧
    -matMul (quatR i) (quatR i) r c = matId 4 r c := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    intro r c <;> fin_cases r <;> fin_cases c <;> decide +kernel

variable {n : Nat}

lemma xs (f g : Fin n → Bool) :
    boolXorSum (fun i => xor (f i) (g i)) = xor (boolXorSum f) (boolXorSum g) := by
  suffices ∀ k (h : k ≤ n), boolXorAux k n h (fun i => xor (f i) (g i)) =
      xor (boolXorAux k n h f) (boolXorAux k n h g) from this n le_rfl
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    rw [boolXorAux, boolXorAux, boolXorAux, ih]
    exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d) =
      xor (xor a c) (xor b d) by decide) _ _ _ _

lemma single (i : Fin n) (f : Fin n → Bool) :
    boolXorSum (fun j => f j && boolBasis i j) = f i := by
  suffices ∀ k (h : k ≤ n), boolXorAux k n h (fun j => f j && boolBasis i j) =
      if i.val < k then f i else false by simpa [boolXorSum, i.isLt] using this n le_rfl
  intro k
  induction k with
  | zero => simp [boolXorAux]
  | succ k ih =>
    intro h
    rw [boolXorAux, ih]
    by_cases e : (⟨k,h⟩ : Fin n) = i
    · subst i
      simp [boolBasis]
    · have ne : k ≠ i.val := fun a => e (Fin.ext a)
      simp [boolBasis, e, show i.val < k + 1 ↔ i.val < k by omega]

lemma sl (u v w : BoolVec n) :
    upperSign n (boolVecAdd u v) w = upperSign n u w * upperSign n v w := by
  have e : upperForm n (boolVecAdd u v) w = xor (upperForm n u w) (upperForm n v w) := by
    simp only [upperForm, boolVecAdd, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, xs]
  unfold upperSign
  rw [e]
  cases upperForm n u w <;> cases upperForm n v w <;> decide

lemma sr (u v w : BoolVec n) :
    upperSign n u (boolVecAdd v w) = upperSign n u v * upperSign n u w := by
  have e : upperForm n u (boolVecAdd v w) = xor (upperForm n u v) (upperForm n u w) := by
    simp only [upperForm, boolVecAdd, Bool.and_xor_distrib_left, xs]
  unfold upperSign
  rw [e]
  cases upperForm n u v <;> cases upperForm n u w <;> decide

lemma sb (i j : Fin n) : upperSign n (boolBasis i) (boolBasis j) =
    if i.val < j.val then -1 else 1 := by
  simp only [upperSign, upperForm, single, decide_eq_true_eq]

lemma bc (u v : BoolVec n) : boolVecAdd u v = boolVecAdd v u :=
  (boolVecGrp n).add_comm u v

lemma ba (u v w : BoolVec n) :
    boolVecAdd (boolVecAdd u v) w = boolVecAdd u (boolVecAdd v w) :=
  (boolVecGrp n).add_assoc u v w

lemma bz (u : BoolVec n) : boolVecAdd u u = (fun _ => false) :=
  (boolVecGrp n).add_self u

lemma zl (u : BoolVec n) : upperSign n (fun _ => false) u = 1 := by
  rw [← bz u, sl]
  unfold upperSign
  split <;> decide

lemma zr (u : BoolVec n) : upperSign n u (fun _ => false) = 1 := by
  rw [← bz u, sr]
  unfold upperSign
  split <;> decide

lemma bl (u v w : BoolVec n) :
    boolVecAdd u (boolVecAdd v w) = boolVecAdd v (boolVecAdd u w) := by
  rw [← ba, bc u v, ba]

def pairOp (u v : BoolVec n) := regComp (leftTwistedReg n u) (rightTwistedReg n v)

lemma prodOp (g : Mat n) (i j k l : Fin n) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (univOminus1Gen g i j) (univOminus1Gen g k l) f x =
    g i j * g k l * (upperSign n (boolBasis k) (boolBasis i) *
      upperSign n (boolBasis j) (boolBasis l) *
      pairOp (boolVecAdd (boolBasis i) (boolBasis k))
        (boolVecAdd (boolBasis j) (boolBasis l)) f x) := by
  simp only [univOminus1Gen, pairOp, regComp, regSmul, leftTwistedReg, rightTwistedReg,
    sl, sr, ba, bc, bl]
  ring

lemma pz (f : BoolVec n → Int) (x : BoolVec n) :
    pairOp (fun _ => false) (fun _ => false) f x = f x := by
  have e (y : BoolVec n) : boolVecAdd (fun _ => false) y = y := (boolVecGrp n).zero_add y
  simp only [pairOp, regComp, leftTwistedReg, rightTwistedReg, zl, zr, e, one_mul]
  exact congrArg f ((bc x (fun _ => false)).trans (e x))

lemma swap (i j : Fin n) (h : i ≠ j) :
    upperSign n (boolBasis i) (boolBasis j) = -upperSign n (boolBasis j) (boolBasis i) := by
  rw [sb, sb]
  split_ifs <;> omega

lemma diag (i : Fin n) : upperSign n (boolBasis i) (boolBasis i) = 1 := by simp [sb]

end Twist
open Twist

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_118124.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G p s A
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j k l m n x y z
      unfold doiTakeuchiMul
      rw [A.mul_smul_left, A.mul_smul_right, A.smul_mul_assoc, A.smul_mul_assoc,
        A.mul_assoc, transport]
      have h := s.cocycle i k m
      have e := s.cocycle j l n
      rw [show s.val (p.add i k) m * s.val (p.add j l) n * (s.val i k * s.val j l) =
        s.val i (p.add k m) * s.val j (p.add l n) * (s.val k m * s.val l n) by
          linear_combination s.val j l * s.val (p.add j l) n * h +
            s.val k m * s.val i (p.add k m) * e]
    · intro i j x
      simp only [doiTakeuchiMul, s.norm_left, s.norm_right, one_mul, A.smul_one,
        A.one_mul, A.mul_one, and_self]
    · intro i j k l m n
      unfold comulTwistFactor
      rcases s.is_sign k l with h|h <;> rw [h] <;> ring
    · intro i j k l x y
      unfold doiTakeuchiMul altBichar
      rw [A.mul_comm, transport, A.smul_mul_assoc]
      have h : s.val i k * s.val j l =
          s.val i k * s.val k i * (s.val j l * s.val l j) * (s.val k i * s.val l j) := by
        rcases s.is_sign k i with e|e <;> rcases s.is_sign l j with f|f <;> rw [e,f] <;> ring
      rw [h]
  · intro a b c d
    dsimp only [zakModel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [matAdd, matMul, matSmul, matNeg, matId, zakEA, zakEB, intSum, intSumAux] <;> ring
  · intro a b c d h
    have H (i j : Fin 2) := congrFun (congrFun h i) j
    have h₁ := H 0 0
    have h₂ := H 0 1
    have h₃ := H 1 0
    have h₄ := H 1 1
    norm_num [matAdd, matMul, matSmul, matZero, matId, zakEA, zakEB, intSum, intSumAux]
      at h₁ h₂ h₃ h₄
    omega
  · intro g i j k l
    refine ⟨?_, ?_, ?_⟩ <;> intro a b <;> funext r c <;>
      simp only [matNeg, qp] <;> rw [qc i j k l] <;> split_ifs <;> first | contradiction | ring
  · intro g h
    constructor
    · intro i j
      funext r c
      simp only [qp, fun k => (qo i j k r c).1, scaleSum, h.1]
      by_cases e : i = j
      · subst j
        simp [(qo i i 0 r c).2.2.1]
      · simp [e, matZero]
    · intro i j
      funext r c
      simp only [qp, fun k => (qo i j k r c).2.1, scaleSum, h.2]
      by_cases e : i = j
      · subst j
        simp [(qo i i 0 r c).2.2.2]
      · simp [e, matZero]
  · intro c h
    have H (i j : Fin 4) := congrFun (congrFun h i) j
    have e00 := H 0 0
    have e11 := H 1 1
    have e22 := H 2 2
    have e33 := H 3 3
    have e01 := H 0 1
    have e23 := H 2 3
    have e02 := H 0 2
    have e13 := H 1 3
    have e03 := H 0 3
    have e12 := H 1 2
    norm_num [intSum, intSumAux, matZero, matMul, quatL, quatR] at e00 e11 e22 e33 e01 e23 e02 e13 e03 e12
    intro i j
    fin_cases i <;> fin_cases j <;> linarith!
  · intro n _
    let s : SignCocycle (boolVecGrp n) := {
      val := upperSign n
      is_sign := by intros; unfold upperSign; split <;> simp
      norm_left := zl
      norm_right := zr
      cocycle := by
        intro u v w
        change upperSign n u v * upperSign n (boolVecAdd u v) w =
          upperSign n v w * upperSign n u (boolVecAdd v w)
        rw [sl, sr]
        ring }
    refine ⟨s, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [altBichar, s, sb]
      split_ifs <;> omega
    · intro u v
      refine ⟨?_, ?_, ?_⟩ <;> funext f x <;>
        simp only [s, regComp, regSmul, leftTwistedReg, rightTwistedReg, sl, sr, ba, bc, bl] <;> ring
    · intro g i j k l
      refine ⟨?_, ?_, ?_⟩ <;> intro a b <;> funext f x <;>
        simp only [regNeg, prodOp] <;>
        rw [bc (boolBasis i) (boolBasis k), bc (boolBasis j) (boolBasis l)]
      · rw [a, swap j l b]; ring
      · rw [b, swap i k a]; ring
      · rw [swap i k a, swap j l b]; ring
    · intro g h
      constructor
      · intro i j
        funext f x
        simp only [regSum, prodOp, diag, bz, scaleSum, h.1]
        by_cases e : i = j
        · subst j
          simp [diag, bz, pz, regId]
        · simp [e, regSmul]
      · intro i j
        funext f x
        simp only [regSum, prodOp, diag, bz, scaleSum, h.2]
        by_cases e : i = j
        · subst j
          simp [diag, bz, pz, regId]
        · simp [e, regSmul]
    · intro i j h
      have e := congrFun (congrFun h (fun _ => 1)) (fun _ => false)
      simp only [regComp, leftTwistedReg, rightTwistedReg, regSmul, zero_mul,
        mul_one, upperSign] at e
      split_ifs at e <;> contradiction
