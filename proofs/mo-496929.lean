import OMAStatements.S_mo_496929
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_496929.Solution

private lemma cx_ext {A : Type} {z w : Cx A}
    (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [Cx.mk.injEq]
  exact ⟨hre, him⟩

private lemma mat2_ext {A : Type} {X Y : Mat2Cx A}
    (h00 : X.m00 = Y.m00) (h01 : X.m01 = Y.m01)
    (h10 : X.m10 = Y.m10) (h11 : X.m11 = Y.m11) : X = Y := by
  cases X
  cases Y
  simp only [Mat2Cx.mk.injEq]
  exact ⟨h00, h01, h10, h11⟩

private def cxSub {A : Type} [Sub A] (z w : Cx A) : Cx A :=
  ⟨z.re - w.re, z.im - w.im⟩

private def mat2Tr {A : Type} [Add A] (X : Mat2Cx A) : Cx A :=
  cxAdd X.m00 X.m11

private def mat2Det {A : Type} [CommRing A] (X : Mat2Cx A) : Cx A :=
  cxSub (cxMul X.m00 X.m11) (cxMul X.m01 X.m10)

private lemma cxMul_one_left {A : Type} [CommRing A] (z : Cx A) :
    cxMul ⟨1, 0⟩ z = z := by
  apply cx_ext <;> dsimp [cxMul] <;> ring

private lemma cxMul_comm {A : Type} [CommRing A] (x y : Cx A) :
    cxMul x y = cxMul y x := by
  apply cx_ext <;> dsimp [cxMul] <;> ring

private lemma cxMul_assoc {A : Type} [CommRing A] (x y z : Cx A) :
    cxMul (cxMul x y) z = cxMul x (cxMul y z) := by
  apply cx_ext <;> dsimp [cxMul] <;> ring

private lemma mat2Mul_one_left {A : Type} [CommRing A] (X : Mat2Cx A) :
    mat2Mul mat2One X = X := by
  apply mat2_ext <;> apply cx_ext <;> dsimp [mat2Mul, mat2One, cxAdd, cxMul] <;> ring

private lemma mat2Mul_assoc {A : Type} [CommRing A] (X Y Z : Mat2Cx A) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  apply mat2_ext <;> apply cx_ext <;> dsimp [mat2Mul, cxAdd, cxMul] <;> ring

private lemma mat2Tr_mul_comm {A : Type} [CommRing A] (X Y : Mat2Cx A) :
    mat2Tr (mat2Mul X Y) = mat2Tr (mat2Mul Y X) := by
  apply cx_ext <;> dsimp [mat2Tr, mat2Mul, cxAdd, cxMul] <;> ring

private lemma mat2Det_one {A : Type} [CommRing A] :
    mat2Det (mat2One : Mat2Cx A) = ⟨1, 0⟩ := by
  apply cx_ext <;> dsimp [mat2Det, mat2One, cxSub, cxMul] <;> ring

private lemma mat2Det_mul {A : Type} [CommRing A] (X Y : Mat2Cx A) :
    mat2Det (mat2Mul X Y) = cxMul (mat2Det X) (mat2Det Y) := by
  apply cx_ext <;> dsimp [mat2Det, mat2Mul, cxAdd, cxSub, cxMul] <;> ring

private lemma skewHerm2_conj_eq {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A) :
    skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) := by
  apply mat2_ext <;> apply cx_ext <;>
    dsimp [skewHerm2ToMat, conjU2, mat2Mul, mat2Adj, cxAdd, cxMul, cxConj] <;> ring

private lemma c1Form_conjU2 {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A)
    (hU : IsUnitary2 U) : c1Form (conjU2 U Ω) = c1Form Ω := by
  have htr : mat2Tr (skewHerm2ToMat (conjU2 U Ω)) = mat2Tr (skewHerm2ToMat Ω) := by
    rw [skewHerm2_conj_eq, mat2Tr_mul_comm, ← mat2Mul_assoc, hU.1, mat2Mul_one_left]
  exact congrArg (fun z : Cx A => -z.im) htr

private lemma c2Form_conjU2 {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A)
    (hU : IsUnitary2 U) : c2Form (conjU2 U Ω) = c2Form Ω := by
  have hdetU : cxMul (mat2Det U) (mat2Det (mat2Adj U)) = ⟨1, 0⟩ := by
    rw [← mat2Det_mul, hU.2, mat2Det_one]
  have hdet : mat2Det (skewHerm2ToMat (conjU2 U Ω)) = mat2Det (skewHerm2ToMat Ω) := by
    rw [skewHerm2_conj_eq, mat2Det_mul, mat2Det_mul, cxMul_assoc,
      cxMul_comm (mat2Det (skewHerm2ToMat Ω)) (mat2Det (mat2Adj U)),
      ← cxMul_assoc, hdetU, cxMul_one_left]
  have hre := congrArg Cx.re hdet
  dsimp [mat2Det, skewHerm2ToMat, cxSub, cxMul] at hre
  dsimp [c2Form]
  linear_combination -hre

private lemma c2_eq_pfaffian {A : Type} [CommRing A] (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) := by
  dsimp [c2Form, pfaffian4, realifyU2]
  ring

private lemma chern_eq_trace {A : Type} [CommRing A] (Ω : SkewHerm2 A) :
    2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  dsimp [c1Form, c2Form, negTraceSq4, realifyU2]
  ring

end OMA.S_mo_496929.Solution

open OMA.S_mo_496929 OMA.S_mo_496929.Solution in
theorem OMA.solution : type_of% @OMA.S_mo_496929.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ Ω
    exact ⟨c2_eq_pfaffian Ω, chern_eq_trace Ω⟩
  · intro K _ _ Ω
    dsimp [c1Form, p1Form, pfaffian4, realifyU2]
    ring
  · intro A _ U Ω hU
    have hc1 := c1Form_conjU2 U Ω hU
    have hc2 := c2Form_conjU2 U Ω hU
    refine ⟨skewHerm2_conj_eq U Ω, hc1, hc2, ?_, ?_⟩
    · rw [← c2_eq_pfaffian, ← c2_eq_pfaffian, hc2]
    · rw [← chern_eq_trace, ← chern_eq_trace, hc1, hc2]
  · refine ⟨?_, ?_, ?_⟩
    · intro σ χ η hη
      have h0 : η = 0 := by linarith
      simp [apsC1Sq, h0, Int.cast_add, Int.cast_mul]
    · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ hη
      dsimp [apsC1Sq]
      push_cast
      linear_combination 3 * hη
    · intro σ χ n hn
      dsimp [apsC1Sq] at hn
      have hq : ((3 * (3 * σ + 2 * χ - n) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
        push_cast
        linear_combination 3 * hn
      have hz : 3 * (3 * σ + 2 * χ - n) = 2 := by exact_mod_cast hq
      omega
