import OMAStatements.S_mo_207100
import Mathlib

open OMA.S_mo_207100

namespace SpinProof

private lemma extC {x y : CInt} (h : x.re = y.re) (g : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

local instance : Zero CInt := ⟨CInt.zero⟩
local instance : One CInt := ⟨CInt.one⟩
local instance : Add CInt := ⟨CInt.add⟩
local instance : Mul CInt := ⟨CInt.mul⟩

private lemma ar (a b : CInt) : (a + b).re = a.re + b.re := rfl
private lemma ai (a b : CInt) : (a + b).im = a.im + b.im := rfl
private lemma mr (a b : CInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma mi (a b : CInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private lemma zr : (0 : CInt).re = 0 := rfl
private lemma zi : (0 : CInt).im = 0 := rfl
private lemma ur : (1 : CInt).re = 1 := rfl
private lemma ui : (1 : CInt).im = 0 := rfl

local instance : CommSemiring CInt where
  nsmul := nsmulRec
  add_assoc := by intros; apply extC <;> simp only [ar, ai] <;> ring
  add_comm := by intros; apply extC <;> simp only [ar, ai] <;> ring
  zero_add := by intros; apply extC <;> simp only [ar, ai] <;> simp [zr, zi]
  add_zero := by intros; apply extC <;> simp only [ar, ai] <;> simp [zr, zi]
  mul_assoc := by intros; apply extC <;> simp only [mr, mi] <;> ring
  mul_comm := by intros; apply extC <;> simp only [mr, mi] <;> ring
  one_mul := by intros; apply extC <;> simp only [mr, mi] <;> simp [ur, ui]
  mul_one := by intros; apply extC <;> simp only [mr, mi] <;> simp [ur, ui]
  zero_mul := by intros; apply extC <;> simp only [mr, mi] <;> simp [zr, zi]
  mul_zero := by intros; apply extC <;> simp only [mr, mi] <;> simp [zr, zi]
  left_distrib := by intros; apply extC <;> simp only [ar, ai, mr, mi] <;> ring
  right_distrib := by intros; apply extC <;> simp only [ar, ai, mr, mi] <;> ring

private lemma mulC (x y : CInt) : x.mul y = x * y := rfl
private lemma addC (x y : CInt) : x.add y = x + y := rfl
private lemma zeroC : CInt.zero = 0 := rfl
private lemma oneC : CInt.one = 1 := rfl

private lemma sumC (n : ℕ) (f : Fin n → CInt) : sumCInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumCInt, zeroC]
  | succ n ih => rw [sumCInt, addC, ih, Fin.sum_univ_castSucc]; rfl

variable {n : ℕ}

private lemma mm (A B : Mat n) (i j : Fin n) :
    matMul A B i j = ∑ k, A i k * B k j := sumC _ _

private lemma assoc (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma cyclic (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, sumC, mm]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private lemma diag (A B : Mat n) (i j : Fin n) :
    matMul (expDiag A) B i j = A i i * B i j := by
  simp [mm, expDiag, zeroC, ite_mul]

private lemma scalar (s : CInt) (A : Mat n) (i j : Fin n) :
    matMul (matSmul s (matOne n)) A i j = s * A i j := by
  simp [mm, matSmul, matOne, mulC, zeroC, oneC, mul_ite, ite_mul]

private lemma norm (z : CInt) : z * z.conj = CInt.ofInt z.normSq := by
  apply extC <;> simp [mr, mi, CInt.conj, CInt.ofInt, CInt.normSq]; ring

private lemma first : Part1CommutingSquare := by
  intro n c H A h
  have hh : matMul H (matAdj H) = matSmul (CInt.ofInt (n * c)) (matOne n) :=
    funext fun i => funext (h.2 i)
  have ht : matTrace (matMul (matAdj H) (matMul A H)) =
      CInt.ofInt (n * c) * matTrace A := by
    rw [cyclic, assoc, hh, cyclic]
    simp only [matTrace, sumC, scalar, Finset.mul_sum]
  refine ⟨ht, ?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    have d (B : Mat n) :
        matMul H (matMul (expDiag B) (matAdj H)) i i = CInt.ofInt c * matTrace B := by
      rw [mm, matTrace, sumC, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [diag, matAdj, mul_left_comm, norm, h.1, mul_comm]
    have hc : CInt.ofInt c * CInt.ofInt (n * c) = CInt.ofInt (n * c * c) := by
      apply extC <;> simp [mr, mi, CInt.ofInt]; ring
    simp only [expDiag, if_true, matSmul, matOne, mulC, oneC, mul_one]
    change matMul H (matMul (expDiag _) (matAdj H)) i i = _
    rw [d, ht, ← mul_assoc, hc]
  · simp [expDiag, matSmul, matOne, e, zeroC, mulC]

private lemma listC (l : List CInt) : listSumCInt l = l.sum := by
  induction l <;> simp_all [listSumCInt, addC, zeroC]

private lemma rangeC (n : ℕ) (f : Fin n → CInt) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih,
      Fin.sum_univ_succ]
    rfl

private lemma leftPow (W : Mat n) (L : ℕ) :
    matMul W (matPow W L) = matPow W (L + 1) := by
  induction L with
  | zero =>
    funext i j
    simp [matPow, mm, matOne, oneC, zeroC, mul_ite, ite_mul]
  | succ L ih =>
    rw [matPow, ← assoc, ih]
    rfl

private lemma flat {α : Type} (l : List α) (f : α → List CInt) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l <;> simp_all

private lemma scale (x : CInt) (l : List CInt) :
    x * l.sum = (l.map fun y => x * y).sum := by
  induction l <;> simp_all [mul_add]

private lemma chain (W : Mat n) (L : ℕ) (a b : Fin n) :
    chainPartFn W L a b = matPow W (L + 1) a b := by
  induction L generalizing a with
  | zero =>
    simp [chainPartFn, allSpins, listC, chainWeight, matPow, mm, matOne, oneC, zeroC, ite_mul]
  | succ L ih =>
    rw [← leftPow, mm, ← rangeC, chainPartFn, allSpins, listC, List.map_flatMap,
      flat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    rw [← ih, chainPartFn, listC, scale]
    simp [Function.comp_def, chainWeight, mulC]

private lemma second : Part2StatMechBridge := by
  refine ⟨fun _ L W => chain W L, ?_⟩
  intro n L W
  simp only [cyclePartFn, chain, matTrace]

private lemma two : CInt.ofInt 2 = 2 := by decide
private lemma three : CInt.ofInt 3 = 3 := by decide

private lemma powOne (W : Mat n) : matPow W 1 = W := by
  funext i j
  simp [matPow, mm, matOne, oneC, zeroC, ite_mul]

set_option maxHeartbeats 1000000 in
private lemma third : Part3TypeIIAndConcreteModels := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c H
    simp only [IsComplexHadamard, IsTypeIISpinModel, and_congr_left_iff]
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [matAdj, mulC, norm]
    exact ⟨fun h => congrArg CInt.ofInt h, fun h => congrArg CInt.re h⟩
  · unfold IsComplexHadamard
    decide
  · unfold IsComplexHadamard
    decide
  · intro x y
    have a : isingMat x y 0 0 = x := rfl
    have b : isingMat x y 0 1 = y := rfl
    have c : isingMat x y 1 0 = y := rfl
    have d : isingMat x y 1 1 = x := rfl
    rw [second.2, second.2]
    have p (W : Mat 2) : matPow W 2 = matMul W W := by rw [matPow, powOne]
    have q (W : Mat 2) : matPow W 3 = matMul (matMul W W) W := by rw [matPow, p]
    norm_num only [p, q, matTrace, sumC, mm, Fin.sum_univ_two, a, b, c, d,
      addC, mulC, two, three]
    constructor <;> ring

private lemma ones (n : ℕ) : sumCInt n (fun _ => CInt.one) = CInt.ofInt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumCInt, ih]
    simp [CInt.add, CInt.one, CInt.ofInt]

private lemma fourth : Part4JonesProjection := by
  refine ⟨?_, ones, ?_⟩
  · intro n i j
    simp only [matMul, jonesProj, matSmul, mulC, oneC, mul_one]
    exact ones n
  · intro n A i j
    rw [mm]
    simp only [diag, jonesProj, oneC, one_mul, mul_one, matSmul, mulC, matTrace, sumC]

end SpinProof

theorem OMA.solution : type_of% @OMA.S_mo_207100.main :=
  ⟨SpinProof.first, SpinProof.second, SpinProof.third, SpinProof.fourth⟩
