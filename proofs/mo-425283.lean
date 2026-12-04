import OMAStatements.S_mo_425283
open OMA.S_mo_425283
open PowerSeries
section
variable {R : Type} [CommRing R]

lemma oma_has (f : PowerSeries R) (hf : constantCoeff f = 0) : HasSubst f := by
  exact HasSubst.of_constantCoeff_zero hf

lemma oma_xhas (f : PowerSeries R) : HasSubst (X * f) := by
  apply oma_has
  simp

lemma oma_cancel_x {f g : PowerSeries R} (e : X * f = X * g) : f = g := by
  ext n
  simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) e

lemma oma_input_unit (h : PowerSeries R) : IsUnit (coeff 1 (reversionInput h)) := by
  change IsUnit (coeff (0 + 1) (X * invOfUnit h 1))
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]
  simp

noncomputable def oma_rev (h : PowerSeries R) : PowerSeries R :=
  (reversionInput h).substInvOfIsUnit (oma_input_unit h)

lemma oma_rev_zero (h : PowerSeries R) : constantCoeff (oma_rev h) = 0 := by
  exact constantCoeff_substInvOfIsUnit (reversionInput h) (oma_input_unit h)

lemma oma_xtransform (h : PowerSeries R) : X * narayanaTransform h = oma_rev h := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, oma_rev_zero]
    simp
  | succ n =>
    rw [coeff_succ_X_mul]
    exact coeff_mk n (fun m => coeff (m + 1) (oma_rev h))

lemma oma_input_zero (h : PowerSeries R) : constantCoeff (reversionInput h) = 0 := by
  simp [reversionInput]

lemma oma_assoc (f g h : PowerSeries R) (hg : HasSubst g) (hh : HasSubst h) :
    subst h (subst g f) = subst (subst h g) f := by
  exact congrFun (subst_comp_subst (R := R) hg hh) f

lemma oma_subst_one (f : PowerSeries R) (hf : HasSubst f) :
    subst f (1 : PowerSeries R) = 1 := by
  ext n
  rw [coeff_subst' hf, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_one, hd]

lemma oma_const_subst (f g : PowerSeries R) (hg : constantCoeff g = 0) :
    constantCoeff (subst g f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff]
  rw [coeff_subst' (oma_has g hg)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    simp [coeff_zero_eq_constantCoeff, hg, zero_pow hd]

lemma oma_coeff_square (f : PowerSeries R) (n : ℕ) :
    coeff n (subst (X ^ 2 : PowerSeries R) f) =
      if 2 ∣ n then coeff (n / 2) f else 0 := by
  have hx : HasSubst (X ^ 2 : PowerSeries R) := oma_has _ (by simp)
  rw [coeff_subst' hx]
  simp only [smul_eq_mul, ← pow_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ (n / 2)]
  · have hn : n = 2 * (n / 2) ↔ 2 ∣ n := by omega
    simp only [hn]
  · intro d hd
    have hn : n ≠ 2 * d := by omega
    simp [hn]

lemma oma_inverse_right (h : PowerSeries R) : subst (oma_rev h) (reversionInput h) = X := by
  exact subst_substInvOfIsUnit_right _ (oma_input_zero h) (oma_input_unit h)

lemma oma_inverse_left (h : PowerSeries R) : subst (reversionInput h) (oma_rev h) = X := by
  exact subst_substInvOfIsUnit_left _ (oma_input_zero h) (oma_input_unit h)

lemma oma_inverse_mul (h q : PowerSeries R) (h0 : constantCoeff h = 1) (hq : HasSubst q) :
    subst q (invOfUnit h 1) * subst q h = 1 := by
  rw [← subst_mul hq, invOfUnit_mul _ _ (by simpa using h0), oma_subst_one q hq]

lemma oma_transform_spec (h : PowerSeries R) (h0 : constantCoeff h = 1) :
    narayanaTransform h = subst (X * narayanaTransform h) h := by
  rw [oma_xtransform]
  let q := oma_rev h
  have hq : HasSubst q := oma_has _ (oma_rev_zero h)
  have he : q * subst q (invOfUnit h 1) = X := by
    simpa only [reversionInput, subst_mul hq, subst_X hq] using
      (show subst q (reversionInput h) = X from oma_inverse_right h)
  apply oma_cancel_x
  rw [oma_xtransform]
  change q = X * subst q h
  rw [← he, mul_assoc, oma_inverse_mul h q h0 hq, mul_one]

lemma oma_transform_const (h : PowerSeries R) (h0 : constantCoeff h = 1) :
    constantCoeff (narayanaTransform h) = 1 := by
  calc
    constantCoeff (narayanaTransform h) =
        constantCoeff (subst (X * narayanaTransform h) h) :=
      congrArg constantCoeff (oma_transform_spec h h0)
    _ = 1 := by rw [oma_const_subst _ _ (by simp), h0]

lemma oma_transform_unique (h f : PowerSeries R) (h0 : constantCoeff h = 1)
    (hf : f = subst (X * f) h) : narayanaTransform h = f := by
  let q := X * f
  have hq : HasSubst q := oma_xhas f
  have hp : subst q (reversionInput h) = X := by
    rw [reversionInput, subst_mul hq, subst_X hq]
    change (X * f) * subst q (invOfUnit h 1) = X
    calc
      (X * f) * subst q (invOfUnit h 1) = X * (subst q (invOfUnit h 1) * f) := by ring
      _ = X := by
        rw [show f = subst q h from hf, oma_inverse_mul h q h0 hq, mul_one]
  apply oma_cancel_x
  rw [oma_xtransform]
  change oma_rev h = q
  calc
    oma_rev h = subst X (oma_rev h) := (X_subst _).symm
    _ = subst (subst q (reversionInput h)) (oma_rev h) := by rw [hp]
    _ = subst q (subst (reversionInput h) (oma_rev h)) :=
      (oma_assoc _ _ _ (oma_has _ (oma_input_zero h)) hq).symm
    _ = q := by rw [oma_inverse_left, subst_X hq]

lemma oma_comp_transform (h : PowerSeries R) (h0 : constantCoeff h = 1) :
    narayanaTransform (subst (X ^ 2 : PowerSeries R) h) =
      subst (X ^ 2 : PowerSeries R) (narayanaTransform (narayanaTransform h)) := by
  let f := narayanaTransform h
  let g := narayanaTransform f
  let z : PowerSeries R := X ^ 2
  have hz0 : constantCoeff z = 0 := by simp [z]
  have hz := oma_has z hz0
  have hf : f = subst (X * f) h := oma_transform_spec h h0
  have hg : g = subst (X * g) f := oma_transform_spec f (oma_transform_const h h0)
  have he : g = subst (X * g ^ 2) h := calc
    g = subst (X * g) f := hg
    _ = subst (X * g) (subst (X * f) h) := congrArg (subst (X * g)) hf
    _ = subst (subst (X * g) (X * f)) h :=
      oma_assoc h _ _ (oma_xhas f) (oma_xhas g)
    _ = subst (X * g ^ 2) h := by
      rw [subst_mul (oma_xhas g), subst_X (oma_xhas g), ← hg, pow_two, mul_assoc]
  change narayanaTransform (subst z h) = subst z g
  apply oma_transform_unique
  · rw [oma_const_subst _ _ hz0, h0]
  · let u := subst z g
    change subst z g = subst (X * u) (subst z h)
    calc
      subst z g = subst z (subst (X * g ^ 2) h) := congrArg (subst z) he
      _ = subst (subst z (X * g ^ 2)) h :=
        oma_assoc h _ _ (oma_xhas (g ^ 2)) hz
      _ = subst (subst (X * u) z) h := by
        congr 1
        change subst z (X * g ^ 2) = subst (X * u) (X ^ 2 : PowerSeries R)
        simp only [pow_two, subst_mul hz, subst_mul (oma_xhas u), subst_X hz,
          subst_X (oma_xhas u)]
        change z * (u * u) = (X * u) * (X * u)
        rw [show z = X * X from pow_two X]
        ring
      _ = subst (X * u) (subst z h) := (oma_assoc h _ _ hz (oma_xhas u)).symm

lemma oma_weight_const (a : ℕ → R) : constantCoeff (weightSeries a) = 1 := by
  simp [weightSeries]

lemma oma_weight_transform (a : ℕ → R) :
    weightSeries (fun k => narayana k a) = narayanaTransform (weightSeries a) := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff]
    rw [oma_weight_const, oma_transform_const _ (oma_weight_const a)]
  | succ n => simp [weightSeries, narayana]

lemma oma_weight_square (a : ℕ → R) :
    weightSeries (fun k => if 2 ∣ k then a (k / 2) else 0) =
      subst (X ^ 2 : PowerSeries R) (weightSeries a) := by
  ext n
  rw [oma_coeff_square]
  simp only [weightSeries, coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp
  · have hh : 2 ∣ n → n / 2 ≠ 0 := by omega
    by_cases hd : 2 ∣ n
    · simp [hn, hd, hh hd]
    · simp [hn, hd]

end

theorem OMA.solution : type_of% @OMA.S_mo_425283.main := by
  intro n
  let c : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
  change coeff n (narayanaTransform (weightSeries (fun k => narayana k c))) =
    coeff (2 * n) (narayanaTransform (weightSeries (fun k => if 2 ∣ k then c (k / 2) else 0)))
  rw [oma_weight_transform, oma_weight_square, oma_comp_transform _ (oma_weight_const _),
    oma_coeff_square]
  simp
