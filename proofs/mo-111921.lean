import OMAStatements.S_mo_111921

namespace OMA.S_mo_111921_Helper

open OMA.S_mo_111921 WeierstrassCurve

noncomputable section

private lemma curve_equation (x y : ℂ) : curve.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [Affine.equation_iff]
  simp only [curve, zero_mul, add_zero, one_mul]

private lemma curve_nonsingular {x y : ℂ} (heq : y ^ 2 = x ^ 3 + x) (hy : y ≠ 0) :
    curve.Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨(curve_equation x y).mpr heq, Or.inr ?_⟩
  simpa [curve] using hy

private lemma curve_negY (x y : ℂ) : curve.negY x y = -y := by
  simp [curve, Affine.negY]

private lemma curve_addX (x u l : ℂ) : curve.addX x u l = l ^ 2 - x - u := by
  simp [curve, Affine.addX]

private lemma curve_addY (x u y l : ℂ) :
    curve.addY x u y l = l * (x - curve.addX x u l) - y := by
  simp [curve, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  ring

private lemma curve_self_ne_negY {x y : ℂ} (hy : y ≠ 0) : y ≠ curve.negY x y := by
  rw [curve_negY]
  intro h
  apply hy
  linear_combination h / 2

private lemma curve_slope_self {x y : ℂ} (hy : y ≠ 0) :
    curve.slope x x y y = (3 * x ^ 2 + 1) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl (curve_self_ne_negY hy)]
  simp [curve, two_mul]

private lemma doubleX_sub {x y : ℂ} (heq : y ^ 2 = x ^ 3 + x) (hy : y ≠ 0) :
    curve.addX x x (curve.slope x x y y) - x =
      -(3 * x ^ 4 + 6 * x ^ 2 - 1) / (4 * (x ^ 3 + x)) := by
  have ha : x ^ 3 + x ≠ 0 := by rw [← heq]; exact pow_ne_zero 2 hy
  rw [curve_addX, curve_slope_self hy, div_pow,
    show (2 * y) ^ 2 = 4 * (x ^ 3 + x) by linear_combination 4 * heq]
  have hd : 4 * (x ^ 3 + x) ≠ 0 := mul_ne_zero (by norm_num) ha
  apply (eq_div_iff hd).mpr
  rw [sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hd]
  ring

private lemma three_nsmul_point (P : curve.Point) : 3 • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]

private lemma curve_three_torsion {x y : ℂ} (hP : curve.Nonsingular x y)
    (hx : 3 * x ^ 4 + 6 * x ^ 2 - 1 = 0) :
    3 • (Affine.Point.some x y hP : curve.Point) = 0 := by
  have heq := (curve_equation x y).mp hP.left
  have hy : y ≠ 0 := by
    intro hy
    rw [hy] at heq
    have hh : x * (x ^ 2 + 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hh with h | h
    · norm_num [h] at hx
    · have h' : x ^ 2 = -1 := by linear_combination h
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h'] at hx
      norm_num at hx
  have hnot : ¬ (x = x ∧ y = curve.negY x y) :=
    fun h => curve_self_ne_negY hy h.2
  have hX : curve.addX x x (curve.slope x x y y) = x := by
    apply sub_eq_zero.mp
    simpa [hx] using doubleX_sub heq hy
  have hY : curve.addY x x y (curve.slope x x y y) = curve.negY x y := by
    rw [curve_addY, hX, curve_negY]
    simp
  have hadd : (Affine.Point.some x y hP : curve.Point) + Affine.Point.some x y hP =
      -Affine.Point.some x y hP := by
    rw [Affine.Point.add_some hnot, Affine.Point.neg_some]
    congr 1
  rw [three_nsmul_point, hadd, neg_add_cancel]

private def polyN (t : ℂ) : ℂ :=
  t * (t ^ 4 - 12 * t ^ 3 + 30 * t ^ 2 + 36 * t + 9) ^ 2

private def polyD (t : ℂ) : ℂ :=
  (3 * t ^ 2 + 6 * t - 1) ^ 4

private def polyPt (t : ℂ) : ℂ :=
  3 * polyN t ^ 2 + 6 * polyN t * polyD t - polyD t ^ 2

private lemma curve_nine_torsion {x y : ℂ} (hP : curve.Nonsingular x y) (hy : y ≠ 0)
    (ht : polyPt (x ^ 2) = 0) :
    9 • (Affine.Point.some x y hP : curve.Point) = 0 := by
  have heq := (curve_equation x y).mp hP.left
  let A := x ^ 3 + x
  let H := 3 * x ^ 4 + 6 * x ^ 2 - 1
  have hyA : y ^ 2 = A := heq
  have hA : A ≠ 0 := hyA ▸ pow_ne_zero 2 hy
  rw [show (9 : ℕ) = 3 * 3 from rfl, mul_nsmul]
  by_cases hH : H = 0
  · rw [curve_three_torsion hP hH]
    exact nsmul_zero 3
  let l := curve.slope x x y y
  let x2 := curve.addX x x l
  let y2 := curve.addY x x y l
  have hsub : x2 - x = -H / (4 * A) := doubleX_sub heq hy
  have hne : x2 ≠ x := by
    intro h
    exact (div_ne_zero (neg_ne_zero.mpr hH) (mul_ne_zero (by norm_num) hA))
      (hsub.symm.trans (sub_eq_zero.mpr h))
  have hl : l = y * (3 * x ^ 2 + 1) / (2 * A) := by
    rw [show l = _ from curve_slope_self hy]
    field_simp [hy, hA]
    linear_combination -(3 * x ^ 2 + 1) * hyA
  let m := curve.slope x2 x y2 y
  let B := 7 * x ^ 6 + 11 * x ^ 4 + 13 * x ^ 2 + 1
  have hm : m = y * B / (2 * A * H) := by
    rw [show m = (y2 - y) / (x2 - x) from Affine.slope_of_X_ne hne,
      show y2 = l * (x - x2) - y from curve_addY x x y l,
      show x - x2 = -(x2 - x) by ring, hsub, hl]
    field_simp [hA, hH]
    dsimp [A, H, B]
    ring
  have hm2 : m ^ 2 = B ^ 2 / (4 * A * H ^ 2) := by
    rw [hm, div_pow, mul_pow, hyA]
    field_simp [hA, hH]
    ring
  let x3 := curve.addX x2 x m
  let y3 := curve.addY x2 x y2 m
  let T := x * ((x ^ 2) ^ 4 - 12 * (x ^ 2) ^ 3 + 30 * (x ^ 2) ^ 2 + 36 * x ^ 2 + 9)
  have hx3 : x3 = T / H ^ 2 := by
    rw [show x3 = m ^ 2 - x2 - x from curve_addX x2 x m, hm2,
      show x2 = x - H / (4 * A) by linear_combination hsub]
    field_simp [hA, hH]
    dsimp [A, H, B, T]
    ring
  have hd : polyD (x ^ 2) = H ^ 4 := by dsimp [polyD, H]; ring
  have hn : polyN (x ^ 2) = T ^ 2 := by dsimp [polyN, T]; ring
  have hz : x3 ^ 2 = polyN (x ^ 2) / polyD (x ^ 2) := by
    rw [hx3, hd, hn, div_pow, ← pow_mul]
  have hd0 : polyD (x ^ 2) ≠ 0 := hd.symm ▸ pow_ne_zero 4 hH
  have h3 : 3 * x3 ^ 4 + 6 * x3 ^ 2 - 1 = 0 := by
    rw [show x3 ^ 4 = (x3 ^ 2) ^ 2 by ring, hz]
    field_simp [hd0]
    unfold polyPt at ht
    linear_combination ht
  have hnot2 : ¬ (x = x ∧ y = curve.negY x y) :=
    fun h => curve_self_ne_negY hy h.2
  have hnot3 : ¬ (x2 = x ∧ y2 = curve.negY x y) := fun h => hne h.1
  have hadd : ∃ h3P : curve.Nonsingular x3 y3,
      3 • (Affine.Point.some x y hP : curve.Point) = Affine.Point.some x3 y3 h3P := by
    rw [three_nsmul_point, Affine.Point.add_some hnot2, Affine.Point.add_some hnot3]
    exact ⟨_, rfl⟩
  obtain ⟨h3P, hP3⟩ := hadd
  rw [hP3]
  exact curve_three_torsion h3P h3

private lemma mem_divisionField {t : ℂ} (ht : polyPt t = 0) : t ∈ divisionField 9 := by
  have ht0 : t ≠ 0 := by
    intro h
    norm_num [h, polyPt, polyN, polyD] at ht
  have ht1 : t + 1 ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    norm_num [h', polyPt, polyN, polyD] at ht
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x) (by decide : 0 < 2)
  have hx0 : x ≠ 0 := by
    intro h
    apply ht0
    simpa [h] using hx.symm
  have hy0 : y ≠ 0 := by
    intro h
    apply (mul_ne_zero hx0 ht1)
    rw [h] at hy
    linear_combination -hy - x * hx
  have hP := curve_nonsingular hy hy0
  have h9 := curve_nine_torsion hP hy0 (hx.symm ▸ ht)
  have hxmem : x ∈ divisionField 9 :=
    IntermediateField.subset_adjoin ℚ ({Complex.I} ∪ torsionCoordinates 9)
      (Or.inr ⟨x, y, hP, h9, Or.inl rfl⟩)
  rw [← hx]
  exact pow_mem hxmem 2

private def polyQ (s : ℂ) : Polynomial ℂ :=
  Polynomial.C (-107 + (44 / 3) * s + (-28 / 3) * s ^ 2) +
  Polynomial.C (59326 - 8124 * s + (15524 / 3) * s ^ 2) * Polynomial.X +
  Polynomial.C (26807 - 3672 * s + (7016 / 3) * s ^ 2) * Polynomial.X ^ 2 +
  Polynomial.C (-28588 + 3912 * s - (7480 / 3) * s ^ 2) * Polynomial.X ^ 3 +
  Polynomial.C (-2733 + 372 * s - (716 / 3) * s ^ 2) * Polynomial.X ^ 4 +
  Polynomial.C (78 - 12 * s + (20 / 3) * s ^ 2) * Polynomial.X ^ 5 +
  Polynomial.X ^ 6

private lemma polyQ_natDegree (s : ℂ) : (polyQ s).natDegree = 6 := by
  dsimp [polyQ]
  compute_degree!

private lemma polyQ_monic (s : ℂ) : (polyQ s).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyQ_natDegree]
  dsimp [polyQ]
  compute_degree!

private lemma polyQ_nextCoeff (s : ℂ) :
    (polyQ s).nextCoeff = 78 - 12 * s + (20 / 3) * s ^ 2 := by
  rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [polyQ_natDegree]; decide),
    polyQ_natDegree]
  norm_num only [polyQ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, Nat.reduceEqDiff,
    if_false, if_true, mul_zero, mul_one, zero_add, add_zero]

/-- The norm of `a + b * s + c * s ^ 2` modulo `s ^ 3 + 9 * s + 18`. -/
private def cubicNorm (a b c : ℂ) : ℂ :=
  a * ((a - 9 * c) ^ 2 + (9 * b + 18 * c) * b) +
    18 * c * (b * (a - 9 * c) + (9 * b + 18 * c) * c) -
    18 * b * (b ^ 2 - c * (a - 9 * c))

private lemma cubicNorm_eq_zero {a b c s : ℂ} (hs : s ^ 3 + 9 * s + 18 = 0)
    (h : a + b * s + c * s ^ 2 = 0) : cubicNorm a b c = 0 := by
  let u := (a - 9 * c) ^ 2 + (9 * b + 18 * c) * b
  let v := -(b * (a - 9 * c) + (9 * b + 18 * c) * c)
  let w := b ^ 2 - c * (a - 9 * c)
  have he : cubicNorm a b c = (a + b * s + c * s ^ 2) * (u + v * s + w * s ^ 2) -
      (s ^ 3 + 9 * s + 18) * (b * w + c * v + c * w * s) := by
    dsimp [cubicNorm, u, v, w]
    ring
  simp [he, h, hs]

private lemma polyPt_eq_zero {s t : ℂ} (hs : s ^ 3 + 9 * s + 18 = 0)
    (ht : (polyQ s).eval t = 0) : polyPt t = 0 := by
  let a := -321 + 177978 * t + 80421 * t ^ 2 - 85764 * t ^ 3 -
    8199 * t ^ 4 + 234 * t ^ 5 + 3 * t ^ 6
  let b := 44 - 24372 * t - 11016 * t ^ 2 + 11736 * t ^ 3 + 1116 * t ^ 4 - 36 * t ^ 5
  let c := -28 + 15524 * t + 7016 * t ^ 2 - 7480 * t ^ 3 - 716 * t ^ 4 + 20 * t ^ 5
  have he : a + b * s + c * s ^ 2 = 3 * (polyQ s).eval t := by
    simp only [a, b, c, polyQ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hn : cubicNorm a b c = 0 := cubicNorm_eq_zero hs (by rw [he, ht, mul_zero])
  have hid : cubicNorm a b c = 9 * polyPt t := by
    dsimp [cubicNorm, a, b, c, polyPt, polyN, polyD]
    ring
  linear_combination (hid - hn) / -9

private lemma sum_mem_divisionField {m : Multiset ℂ}
    (hm : ∀ r ∈ m, r ∈ divisionField 9) : m.sum ∈ divisionField 9 := by
  induction m using Multiset.induction_on with
  | empty => exact zero_mem _
  | @cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_mem (hm a (Multiset.mem_cons_self a m))
      (ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)))

end

end OMA.S_mo_111921_Helper

open OMA.S_mo_111921 OMA.S_mo_111921_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_111921.main := by
  refine ⟨9, by decide, by decide, ?_⟩
  intro z hz
  let s : ℂ := (9 * z ^ 2 + 57 * z - 66) / 82
  have hs : s ^ 3 + 9 * s + 18 = 0 := by
    dsimp [s]
    linear_combination (729 * z ^ 3 + 13851 * z ^ 2 + 79704 * z + 87264) / 551368 * hz
  have hsplit : (polyQ s).Splits := IsAlgClosed.splits _
  have hmon : (polyQ s).Monic := polyQ_monic s
  let S : ℂ := -78 + 12 * s - (20 / 3) * s ^ 2
  have hsum : S = (polyQ s).roots.sum := by
    have hc := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hmon
    rw [polyQ_nextCoeff] at hc
    dsimp [S]
    linear_combination -hc
  have hS : S ∈ divisionField 9 := by
    rw [hsum]
    apply sum_mem_divisionField
    intro r hr
    exact mem_divisionField (polyPt_eq_zero hs ((Polynomial.mem_roots hmon.ne_zero).mp hr))
  have hz_eq : z = 617 / 224 + 17 / 32 * S + 11 / 2688 * S ^ 2 := by
    dsimp [S, s]
    linear_combination (-66825 * z ^ 5 - 1692900 * z ^ 4 - 12665565 * z ^ 3 -
      3315510 * z ^ 2 + 252727248 * z + 449812608) / 2531881856 * hz
  rw [hz_eq]
  refine add_mem (add_mem ?_ (mul_mem ?_ hS)) (mul_mem ?_ (pow_mem hS 2))
  · exact div_mem (natCast_mem _ 617) (natCast_mem _ 224)
  · exact div_mem (natCast_mem _ 17) (natCast_mem _ 32)
  · exact div_mem (natCast_mem _ 11) (natCast_mem _ 2688)
