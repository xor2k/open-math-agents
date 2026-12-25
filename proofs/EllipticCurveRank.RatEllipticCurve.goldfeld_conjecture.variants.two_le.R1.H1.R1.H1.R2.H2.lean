import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2
import Mathlib

/-!
# Invariance of rational 2-torsion under quadratic twists (`Goldfeld...two_le...R2.H2`)

For a short Weierstrass curve `E : y² = x³ + A x + B` over `ℚ` and `a : ℤ` with `a ≠ 0`,
a point of `E(ℚ)` or `E^a(ℚ)` lies in the 2-torsion subgroup iff it is `0` or `(x, 0)` with
`x³ + A x + B = 0` (resp. `x³ + a² A x + a³ B = 0`). The map `0 ↦ 0`, `(x, 0) ↦ (x / a, 0)`
defines an explicit `AddEquiv` between `E^a(ℚ)[2]` and `E(ℚ)[2]`.
-/

namespace OMA.P_Goldfeld_R2_H2

open EllipticCurveRank WeierstrassCurve WeierstrassCurve.Affine

private lemma y_eq_zero_of_mem_ker_two {W : Affine ℚ}
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x y : ℚ} {h : W.Nonsingular x y}
    (h2 : Point.some x y h ∈ (nsmulAddMonoidHom 2 : W.Point →+ W.Point).ker) :
    y = 0 := by
  have hadd : Point.some x y h + Point.some x y h = 0 := by
    simpa [nsmulAddMonoidHom, two_smul] using h2
  have hneg : Point.some x y h = -Point.some x y h := eq_neg_of_add_eq_zero_left hadd
  rw [Point.neg_some] at hneg
  have hy : y = W.negY x y := by
    injection hneg
  simp only [Affine.negY, ha1, ha3, zero_mul, sub_zero] at hy
  linarith

private lemma mem_ker_two_of_y_eq_zero {W : Affine ℚ}
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x : ℚ} (h : W.Nonsingular x 0) :
    Point.some x 0 h ∈ (nsmulAddMonoidHom 2 : W.Point →+ W.Point).ker := by
  change (2 : ℕ) • Point.some x 0 h = 0
  rw [two_smul]
  have hneg : -Point.some x 0 h = Point.some x 0 h := by
    rw [Point.neg_some]
    have hny : W.negY x 0 = 0 := by
      simp [Affine.negY, ha1, ha3]
    congr 1
  calc Point.some x 0 h + Point.some x 0 h
      = -Point.some x 0 h + Point.some x 0 h := by rw [hneg]
    _ = 0 := neg_add_cancel _

private lemma nonsingular_scale_inv (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0)
    {x : ℚ} (h : (E.quadraticTwist a).Nonsingular x 0) :
    E.toWeierstrass.Nonsingular (x / (a : ℚ)) 0 := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [nonsingular_iff] at h ⊢
  rw [equation_iff] at h ⊢
  simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass,
    zero_mul, add_zero, sq, mul_zero, sub_zero] at h ⊢
  obtain ⟨heq, hder⟩ := h
  refine ⟨?_, ?_⟩
  · have hrel : (x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ) =
        (x ^ 3 + (a : ℚ) * (a : ℚ) * (E.A : ℚ) * x + (a : ℚ) ^ 3 * (E.B : ℚ)) / (a : ℚ) ^ 3 := by
      field_simp [hq]
    rw [hrel, ← heq, zero_div]
  · rcases hder with hdx | hdy
    · left
      intro hzero
      apply hdx
      have hrel : 3 * (x * x) + (a : ℚ) * (a : ℚ) * (E.A : ℚ) =
          (a : ℚ) ^ 2 * (3 * (x / (a : ℚ) * (x / (a : ℚ))) + (E.A : ℚ)) := by
        field_simp [hq]
      rw [hrel, ← hzero, mul_zero]
    · exact absurd (by ring) hdy

private lemma nonsingular_scale_mul (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0)
    {x : ℚ} (h : E.toWeierstrass.Nonsingular x 0) :
    (E.quadraticTwist a).Nonsingular ((a : ℚ) * x) 0 := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [nonsingular_iff] at h ⊢
  rw [equation_iff] at h ⊢
  simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass,
    zero_mul, add_zero, sq, mul_zero, sub_zero] at h ⊢
  obtain ⟨heq, hder⟩ := h
  refine ⟨?_, ?_⟩
  · have hrel : ((a : ℚ) * x) ^ 3 + (a : ℚ) * (a : ℚ) * (E.A : ℚ) * ((a : ℚ) * x) +
        (a : ℚ) ^ 3 * (E.B : ℚ) =
        (a : ℚ) ^ 3 * (x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ)) := by ring
    rw [hrel, ← heq, mul_zero]
  · rcases hder with hdx | hdy
    · left
      intro hzero
      apply hdx
      have hrel : 3 * ((a : ℚ) * x * ((a : ℚ) * x)) + (a : ℚ) * (a : ℚ) * (E.A : ℚ) =
          (a : ℚ) ^ 2 * (3 * (x * x) + (E.A : ℚ)) := by ring
      rw [hrel] at hzero
      rcases mul_eq_zero.mp hzero.symm with hq2 | hdx0
      · exact absurd hq2 (pow_ne_zero 2 hq)
      · exact hdx0.symm
    · exact absurd (by ring) hdy

private lemma add_some_zero_eq {W : Affine ℚ}
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    {x₁ x₂ : ℚ} (h₁ : W.Nonsingular x₁ 0) (h₂ : W.Nonsingular x₂ 0)
    (hne : x₁ ≠ x₂) :
    ∃ h₃ : W.Nonsingular (-(x₁ + x₂)) 0,
      Point.some x₁ 0 h₁ + Point.some x₂ 0 h₂ = Point.some (-(x₁ + x₂)) 0 h₃ := by
  have hadd := Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hne
  have hsl : W.slope x₁ x₂ 0 0 = 0 := by
    simp [Affine.slope, hne]
  have hX : W.addX x₁ x₂ (W.slope x₁ x₂ 0 0) = -(x₁ + x₂) := by
    simp [Affine.addX, hsl, ha1, ha2]
    ring
  have hY : W.addY x₁ x₂ 0 (W.slope x₁ x₂ 0 0) = 0 := by
    simp [Affine.addY, Affine.negY, hsl, ha1, ha3]
  generalize_proofs hns at hadd
  have h₃ : W.Nonsingular (-(x₁ + x₂)) 0 := by
    rwa [hX, hY] at hns
  refine ⟨h₃, ?_⟩
  rw [hadd]
  congr 1

private noncomputable def toFun (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) :
    (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker →
    (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point).ker
  | ⟨Point.zero, _⟩ => ⟨0, zero_mem _⟩
  | ⟨Point.some x y h, h2⟩ =>
    have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl h2
    have h0 : (E.quadraticTwist a).Nonsingular x 0 := hy ▸ h
    ⟨Point.some (x / (a : ℚ)) 0 (nonsingular_scale_inv E ha h0),
      mem_ker_two_of_y_eq_zero rfl rfl (nonsingular_scale_inv E ha h0)⟩

private noncomputable def invFun (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) :
    (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point).ker →
    (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker
  | ⟨Point.zero, _⟩ => ⟨0, zero_mem _⟩
  | ⟨Point.some x y h, h2⟩ =>
    have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl h2
    have h0 : E.toWeierstrass.Nonsingular x 0 := hy ▸ h
    ⟨Point.some ((a : ℚ) * x) 0 (nonsingular_scale_mul E ha h0),
      mem_ker_two_of_y_eq_zero rfl rfl (nonsingular_scale_mul E ha h0)⟩

private lemma left_inv (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) (P) :
    invFun E ha (toFun E ha P) = P := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rcases P with ⟨P, h2⟩
  cases P with
  | zero =>
    apply Subtype.ext
    rfl
  | some x y h =>
    have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl h2
    subst hy
    apply Subtype.ext
    change Point.some ((a : ℚ) * (x / (a : ℚ))) 0
      (nonsingular_scale_mul E ha (nonsingular_scale_inv E ha h)) = Point.some x 0 h
    congr 1
    exact mul_div_cancel₀ x hq

private lemma right_inv (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) (P) :
    toFun E ha (invFun E ha P) = P := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rcases P with ⟨P, h2⟩
  cases P with
  | zero =>
    apply Subtype.ext
    rfl
  | some x y h =>
    have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl h2
    subst hy
    apply Subtype.ext
    change Point.some ((a : ℚ) * x / (a : ℚ)) 0
      (nonsingular_scale_inv E ha (nonsingular_scale_mul E ha h)) = Point.some x 0 h
    congr 1
    exact mul_div_cancel_left₀ x hq

private lemma map_add (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) (P Q) :
    toFun E ha (P + Q) = toFun E ha P + toFun E ha Q := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rcases P with ⟨P, hP2⟩
  rcases Q with ⟨Q, hQ2⟩
  cases P with
  | zero =>
    have h0 : (⟨Point.zero, hP2⟩ :
        (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker) = 0 :=
      rfl
    rw [h0, zero_add]
    change toFun E ha ⟨Q, hQ2⟩ = 0 + toFun E ha ⟨Q, hQ2⟩
    rw [zero_add]
  | some x₁ y₁ h₁ =>
    have hy₁ : y₁ = 0 := y_eq_zero_of_mem_ker_two rfl rfl hP2
    subst hy₁
    cases Q with
    | zero =>
      have h0 : (⟨Point.zero, hQ2⟩ :
          (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker) = 0 :=
        rfl
      rw [h0, add_zero]
      change toFun E ha ⟨Point.some x₁ 0 h₁, hP2⟩ = toFun E ha ⟨Point.some x₁ 0 h₁, hP2⟩ + 0
      rw [add_zero]
    | some x₂ y₂ h₂ =>
      have hy₂ : y₂ = 0 := y_eq_zero_of_mem_ker_two rfl rfl hQ2
      subst hy₂
      by_cases hxx : x₁ = x₂
      · subst hxx
        have hsum0 : (⟨Point.some x₁ 0 h₁, hP2⟩ :
            (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker) +
            ⟨Point.some x₁ 0 h₂, hQ2⟩ = 0 := by
          apply Subtype.ext
          change Point.some x₁ 0 h₁ + Point.some x₁ 0 h₂ = 0
          have : Point.some x₁ 0 h₁ = Point.some x₁ 0 h₂ := rfl
          rw [← this, ← two_smul ℕ]
          exact hP2
        rw [hsum0]
        apply Subtype.ext
        change (0 : E.toWeierstrass.Point) =
          Point.some (x₁ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₁) +
          Point.some (x₁ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₂)
        have : Point.some (x₁ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₁) =
            Point.some (x₁ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₂) := rfl
        rw [← this, ← two_smul ℕ]
        exact (mem_ker_two_of_y_eq_zero rfl rfl (nonsingular_scale_inv E ha h₁)).symm
      · obtain ⟨h₃, hadd⟩ := add_some_zero_eq (W := E.quadraticTwist a) rfl rfl rfl h₁ h₂ hxx
        have hne' : x₁ / (a : ℚ) ≠ x₂ / (a : ℚ) := by
          intro heq
          apply hxx
          have := congrArg (· * (a : ℚ)) heq
          simpa [div_mul_cancel₀ _ hq] using this
        obtain ⟨h₃', hadd'⟩ := add_some_zero_eq (W := E.toWeierstrass) rfl rfl rfl
          (nonsingular_scale_inv E ha h₁) (nonsingular_scale_inv E ha h₂) hne'
        have hsum_sub : (⟨Point.some x₁ 0 h₁, hP2⟩ :
            (nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker) +
            ⟨Point.some x₂ 0 h₂, hQ2⟩ =
            ⟨Point.some (-(x₁ + x₂)) 0 h₃, mem_ker_two_of_y_eq_zero rfl rfl h₃⟩ := by
          apply Subtype.ext
          exact hadd
        rw [hsum_sub]
        apply Subtype.ext
        change Point.some (-(x₁ + x₂) / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₃) =
          Point.some (x₁ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₁) +
          Point.some (x₂ / (a : ℚ)) 0 (nonsingular_scale_inv E ha h₂)
        rw [hadd']
        congr 1
        ring

end OMA.P_Goldfeld_R2_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2.H2 := by
  intro E a ha
  exact ⟨{
    toFun := OMA.P_Goldfeld_R2_H2.toFun E ha
    invFun := OMA.P_Goldfeld_R2_H2.invFun E ha
    left_inv := OMA.P_Goldfeld_R2_H2.left_inv E ha
    right_inv := OMA.P_Goldfeld_R2_H2.right_inv E ha
    map_add' := OMA.P_Goldfeld_R2_H2.map_add E ha
  }⟩
