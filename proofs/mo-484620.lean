import OMAStatements.S_mo_484620

open OMA.S_mo_484620

namespace OMA.Mo484620Counterexample

variable {K : Type*} [Field K]

lemma parameter_sq (h3 : (3 : K) = 0) {t : K} (ht : t ^ 2 = -1) :
    (t - 1) ^ 2 = (t - 1) + 1 := by
  linear_combination ht - t * h3

lemma parameter_pow_four (h3 : (3 : K) = 0) {lam : K}
    (hlam2 : lam ^ 2 = lam + 1) : lam ^ 4 = -1 := by
  calc
    lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    _ = (lam + 1) ^ 2 := by rw [hlam2]
    _ = -1 := by linear_combination hlam2 + (lam + 1) * h3

lemma parameter_ne_zero {lam : K} (hlam4 : lam ^ 4 = -1) : lam ≠ 0 := by
  intro h
  apply neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)
  simpa only [h, zero_pow (by decide : (4 : ℕ) ≠ 0)] using hlam4.symm

lemma parameter_ne_one (h3 : (3 : K) = 0) {lam : K}
    (hlam4 : lam ^ 4 = -1) : lam ≠ 1 := by
  intro h
  have hone : (1 : K) = -1 := by simpa only [h, one_pow] using hlam4
  apply (one_ne_zero : (1 : K) ≠ 0)
  linear_combination h3 - hone

abbrev curve (lam : K) : WeierstrassCurve.Affine K := (legendre lam).toAffine

lemma negY_eq (lam : K) : (curve lam).negY (-1) lam = -lam := by
  simp [curve, WeierstrassCurve.Affine.negY, legendre]

lemma y_ne_negY (h3 : (3 : K) = 0) {lam : K} (hlam0 : lam ≠ 0) :
    lam ≠ (curve lam).negY (-1) lam := by
  rw [negY_eq]
  intro h
  apply hlam0
  linear_combination lam * h3 - h

lemma nonsingular (h3 : (3 : K) = 0) {lam : K} (hlam2 : lam ^ 2 = lam + 1)
    (hne : lam ≠ (curve lam).negY (-1) lam) :
    (curve lam).Nonsingular (-1) lam := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr hne⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only [curve, WeierstrassCurve.toAffine, legendre]
  linear_combination hlam2 + (1 + lam) * h3

lemma slope_eq (h3 : (3 : K) = 0) {lam : K} [DecidableEq K] (hlam4 : lam ^ 4 = -1)
    (hne : lam ≠ (curve lam).negY (-1) lam) :
    (curve lam).slope (-1) (-1) lam lam = -(lam ^ 3) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
  apply (div_eq_iff (sub_ne_zero.mpr hne)).2
  rw [negY_eq]
  dsimp only [curve, WeierstrassCurve.toAffine, legendre]
  linear_combination 2 * hlam4 + (1 + lam) * h3

lemma addX_eq (h3 : (3 : K) = 0) {lam : K} [DecidableEq K]
    (hlam2 : lam ^ 2 = lam + 1) (hlam4 : lam ^ 4 = -1)
    (hne : lam ≠ (curve lam).negY (-1) lam) :
    (curve lam).addX (-1) (-1) ((curve lam).slope (-1) (-1) lam lam) = -1 := by
  rw [slope_eq h3 hlam4 hne, WeierstrassCurve.Affine.addX]
  dsimp only [curve, WeierstrassCurve.toAffine, legendre]
  linear_combination lam ^ 2 * hlam4 - hlam2 + h3

def point {lam : K} (hns : (curve lam).Nonsingular (-1) lam) :
    (curve lam).Point := .some (-1) lam hns

lemma point_ne_zero {lam : K} (hns : (curve lam).Nonsingular (-1) lam) :
    point hns ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero hns

lemma point_double {lam : K} [DecidableEq K] (hns : (curve lam).Nonsingular (-1) lam)
    (hne : lam ≠ (curve lam).negY (-1) lam)
    (hx : (curve lam).addX (-1) (-1) ((curve lam).slope (-1) (-1) lam lam) = -1) :
    point hns + point hns = -point hns := by
  dsimp only [point]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne,
    WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    hx, sub_self, mul_zero, zero_add, eq_self]

lemma point_three_nsmul {lam : K} [DecidableEq K] (hns : (curve lam).Nonsingular (-1) lam)
    (hdouble : point hns + point hns = -point hns) : (3 : ℕ) • point hns = 0 := by
  change (2 + 1 : ℕ) • point hns = 0
  rw [add_nsmul, two_nsmul, one_nsmul, hdouble, neg_add_cancel]

lemma point_xRep {lam : K} (hns : (curve lam).Nonsingular (-1) lam)
    (hlam4 : lam ^ 4 = -1) : (point hns).xRep = ![lam ^ 4, 1] := by
  rw [hlam4]
  rfl

lemma ordinary [Fact (Nat.Prime 3)] {lam : AlgebraicClosure (ZMod 3)}
    (hns : (curve lam).Nonsingular (-1) lam) (hP3 : (3 : ℕ) • point hns = 0) :
    IsOrdinary 3 (legendre lam) :=
  ⟨point hns, point_ne_zero hns, hP3⟩

lemma not_coprime_of_three_nsmul {A : Type*} [AddMonoid A] {P : A}
    (hP0 : P ≠ 0) (hP3 : (3 : ℕ) • P = 0) : ¬ Nat.Coprime (addOrderOf P) 3 := by
  intro hcop
  have hdvd : addOrderOf P ∣ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP3
  have hgcd : Nat.gcd (addOrderOf P) 3 = addOrderOf P := Nat.gcd_eq_left_iff_dvd.mpr hdvd
  change Nat.gcd (addOrderOf P) 3 = 1 at hcop
  exact hP0 (AddMonoid.addOrderOf_eq_one_iff.mp (hgcd.symm.trans hcop))

end OMA.Mo484620Counterexample

open OMA.Mo484620Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro claim
  have hp : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let K := AlgebraicClosure (ZMod 3)
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  let lam : K := t - 1
  have hlam2 : lam ^ 2 = lam + 1 := parameter_sq h3 ht
  have hlam4 := parameter_pow_four h3 hlam2
  have hlam0 := parameter_ne_zero hlam4
  have hne := y_ne_negY h3 hlam0
  have hns := nonsingular h3 hlam2 hne
  have hx := addX_eq h3 hlam2 hlam4 hne
  have hP3 := point_three_nsmul hns (point_double hns hne hx)
  exact not_coprime_of_three_nsmul (point_ne_zero hns) hP3
    (@claim 3 hp (by decide) lam hlam0 (parameter_ne_one h3 hlam4)
      (ordinary hns hP3) 4 (point hns) (Or.inl (point_xRep hns hlam4)))
