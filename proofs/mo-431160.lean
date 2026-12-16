import OMAStatements.S_mo_431160
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ResidueProof

open OMA.S_mo_431160

private lemma exactness (C : CommRingData) (m : Nat) :
    (∀ g₁ g₂ : Fin m → C.R, inclReg C m g₁ = inclReg C m g₂ → g₁ = g₂) ∧
    (∀ r : C.R, ∃ h : QuotRingVec C m, resInf C m h = r) ∧
    (∀ h : QuotRingVec C m, resInf C m h = C.zero ↔
      ∃ g : Fin m → C.R, inclReg C m g = h) := by
  refine ⟨?_, fun r => ⟨fun _ => r, rfl⟩, ?_⟩
  · intro g₁ g₂ h
    funext i
    simpa [inclReg, i.isLt] using congrFun h i.castSucc
  · intro h
    constructor
    · intro hz
      refine ⟨fun i => h i.castSucc, ?_⟩
      funext i
      by_cases hi : i.val < m
      · simp [inclReg, hi]
      · have he : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
        subst i
        simp only [inclReg, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
        exact hz.symm
    · rintro ⟨g, rfl⟩
      simp [inclReg, resInf]

section
variable (C : CommRingData)

local instance ringData : CommRing C.R :=
  @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩ ⟨C.one⟩
    C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul C.left_distrib

private lemma sum_eq (n : Nat) (g : Fin n → C.R) :
    sumFin C n g = ∑ i, g i := by
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumFin, ih]
    rfl

variable {C} {m : Nat}

private lemma shift (f : MonicPoly C m) (t : Fin (m + 1)) (ht : t.val < m) :
    mulX f (basisVec C m t) = basisVec C m ⟨t.val + 1, by omega⟩ := by
  have hn : C.neg C.zero = C.zero := neg_zero
  have hmt : m ≠ t.val := by omega
  funext i
  by_cases hi : i.val = 0
  · simp [mulX, basisVec, hi, hmt, C.zero_mul, hn]
  · have he : i.val - 1 = t.val ↔ i.val = t.val + 1 := by omega
    simp [mulX, basisVec, hi, hmt, C.zero_mul, hn, C.add_zero, he]

private lemma shiftPow (f : MonicPoly C m) (j : Fin (m + 1)) (k : Nat)
    (h : k + j.val ≤ m) :
    mulXPow f k (basisVec C m j) = basisVec C m ⟨k + j.val, by omega⟩ := by
  induction k with
  | zero => simp [mulXPow]
  | succ k ih =>
    rw [mulXPow, ih (by omega), shift f _ (by dsimp; omega)]
    exact congrArg (basisVec C m) (Fin.ext (by dsimp; omega))

private lemma duality (C : CommRingData) (m : Nat) (f : MonicPoly C m) :
    IsBijectiveIso (dualMap f) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) C.R :=
    Matrix.of fun i j => mulXPow f j.val (basisVec C m i.rev) (Fin.last m)
  have he (a : QuotRingVec C m) :
      (fun i : Fin (m + 1) => dualMap f a i.rev) = A.mulVec a := by
    funext i
    unfold dualMap resPairing resInf mulB
    rw [sum_eq]
    exact Finset.sum_congr rfl fun j _ => C.mul_comm _ _
  have ht : A.IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    have hr : i.rev.val = m - i.val := by rw [Fin.val_rev]; omega
    dsimp [A]
    rw [shiftPow f i.rev j.val (by omega)]
    simp only [basisVec, Fin.val_last, if_neg (show m ≠ j.val + i.rev.val by omega)]
    rfl
  have hd (i : Fin (m + 1)) : A i i = 1 := by
    have hr : i.rev.val = m - i.val := by rw [Fin.val_rev]; omega
    dsimp [A]
    rw [shiftPow f i.rev i.val (by omega)]
    simp only [basisVec, Fin.val_last, if_pos (show m = i.val + i.rev.val by omega)]
    rfl
  have hu : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  refine ⟨fun b => A⁻¹.mulVec (fun i => b i.rev), ?_, ?_⟩
  · intro a
    change A⁻¹.mulVec (fun i => dualMap f a i.rev) = a
    rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
  · intro b
    funext j
    have h := congrFun (he (A⁻¹.mulVec (fun i => b i.rev))) j.rev
    simpa only [Fin.rev_rev, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu,
      Matrix.one_mulVec] using h

private lemma traceQuad (C : CommRingData) (f : MonicPoly C 1) (a : QuotRingVec C 1) :
    traceB f a = resPairing f a (derivQuad f) := by
  have ha (x y : C.R) : C.add x y = x + y := rfl
  have hm (x y : C.R) : C.mul x y = x * y := rfl
  have hn (x : C.R) : C.neg x = -x := rfl
  have hz : C.zero = 0 := rfl
  have ho : C.one = 1 := rfl
  simp only [traceB, resPairing, resInf, mulB, sumFin, mulXPow, mulX, basisVec, derivQuad,
    Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, ha, hm, hn, hz, ho]
  ring

private lemma traceCubic (C : CommRingData) (f : MonicPoly C 2) (a : QuotRingVec C 2) :
    traceB f a = resPairing f a (derivCubic f) := by
  have ha (x y : C.R) : C.add x y = x + y := rfl
  have hm (x y : C.R) : C.mul x y = x * y := rfl
  have hn (x : C.R) : C.neg x = -x := rfl
  have hz : C.zero = 0 := rfl
  have ho : C.one = 1 := rfl
  simp only [traceB, resPairing, resInf, mulB, sumFin, mulXPow, mulX, basisVec, derivCubic,
    Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, ha, hm, hn, hz, ho]
  ring

end

private abbrev V := Fin 2 → ℤ

private def product (u v : V) : V := mulB polySqrtNeg5 u v

private lemma prod0 (u v : V) :
    product u v 0 = u 0 * v 0 - 5 * (u 1 * v 1) := by
  change 0 + u 0 * v 0 + u 1 * -(v 1 * 5) = _
  ring

private lemma prod1 (u v : V) :
    product u v 1 = u 0 * v 1 + u 1 * v 0 := by
  change 0 + u 0 * v 1 + u 1 * (v 0 + -(v 1 * 0)) = _
  ring

private def norm5 (v : V) : ℤ := v 0 ^ 2 + 5 * v 1 ^ 2

private lemma norm_mul (u v : V) :
    norm5 (product u v) = norm5 u * norm5 v := by
  unfold norm5
  rw [prod0, prod1]
  ring

private lemma nonprincipal :
    ¬ ∃ g : QuotRingVec intRing 1, ∀ w : QuotRingVec intRing 1,
      InIdeal2OnePlusX w ↔ ∃ q : QuotRingVec intRing 1, mulB polySqrtNeg5 g q = w := by
  change ¬ ∃ g : V, ∀ w : V, InIdeal2OnePlusX w ↔ ∃ q : V, product g q = w
  rintro ⟨g, hg⟩
  let two : V := fun i => if i.val = 0 then 2 else 0
  let both : V := fun _ => 1
  let e : V := fun i => if i.val = 0 then 1 else 0
  have ht : InIdeal2OnePlusX two := by
    refine ⟨e, fun _ => (0 : ℤ), ?_⟩
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  have hb : InIdeal2OnePlusX both := by
    refine ⟨fun _ => (0 : ℤ), e, ?_⟩
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  obtain ⟨p, hp⟩ := (hg two).mp ht
  obtain ⟨q, hq⟩ := (hg both).mp hb
  have hd : norm5 g ∣ 4 := by
    refine ⟨norm5 p, ?_⟩
    rw [← norm_mul, hp]
    rfl
  have hle : norm5 g ≤ 4 := Int.le_of_dvd (by decide) hd
  have hz : g 1 = 0 := by
    unfold norm5 at hle
    by_contra hn
    rcases (show g 1 ≤ -1 ∨ 1 ≤ g 1 by omega) with h | h <;> nlinarith [sq_nonneg (g 0)]
  have hu : g 0 * q 0 = 1 := by
    have h := congrFun hq 0
    simpa [prod0, hz, both] using h
  have he : InIdeal2OnePlusX e := by
    apply (hg e).mpr
    refine ⟨fun i => if i.val = 0 then q 0 else 0, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prod0, hz, hu, e]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change product g _ 1 = (0 : ℤ)
      simp [prod1, hz]
  change ∃ r s : V, ∀ i : Fin 2, product two r i + product both s i = e i at he
  obtain ⟨r, s, h⟩ := he
  have h0 := h 0
  have h1 := h 1
  simp [prod0, prod1, two, both, e] at h0 h1
  omega

end ResidueProof

open ResidueProof in
theorem OMA.solution : type_of% @OMA.S_mo_431160.main :=
  ⟨exactness, duality, traceQuad, traceCubic,
    duality _ _ OMA.S_mo_431160.polySqrtNeg5, nonprincipal⟩
