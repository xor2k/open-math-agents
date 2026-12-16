import OMAStatements.S_mo_373078

open MvPolynomial OMA.S_mo_373078

namespace OMA.Helper

theorem cx {R : Type} [CommRing R] (c0 c1 c2 : R) :
    coeff (Finsupp.single (0 : Fin 2) 2) (C c0 * X 0 ^ 2 + C c1 * X 0 ^ 3 + C c2 * X 0 ^ 4) = c0 := by
  simp [coeff_X_pow, coeff_C_mul, Finsupp.single_eq_single_iff]

noncomputable def toQ : LocalInt 2 →+* ℚ :=
  IsLocalization.lift (M := denominators 2) (S := LocalInt 2) (g := Int.castRingHom ℚ) (by
    rintro ⟨n, hn⟩
    simp only [Int.coe_castRingHom, isUnit_iff_ne_zero]
    rintro h
    norm_cast at h
    subst h
    simp [denominators] at hn
    exact not_isUnit_zero hn)

noncomputable def phi : Target 2 →+* ℚ :=
  IsLocalization.Away.lift (bottVar 2)
    (g := eval₂Hom toQ (fun o => Option.elim o 1 (fun _ => 1/2))) (by simp [bottVar])

theorem v1_unit : IsUnit (intoLocalLazard 2 (v1 2)) := by
  unfold intoLocalLazard
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (v1 2)) (v1 2)

end OMA.Helper

open OMA.Helper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373078.main) := by
  intro hmain
  obtain ⟨f, hc, -⟩ := hmain 2 Nat.prime_two
  have key := hc 2 (X 0) (X 0) (Finsupp.single 0 2) (by simp) (by simp) (by simp)
  simp [law, coord, Finset.sum_range_one] at key
  set a := f (intoLocalLazard 2 (lawCoeff 2 (0, 0)))
  set b := coordCoeff 2 0
  set t := bott 2
  have e1 : C a * X 0 * X 0 = C a * X (0 : Fin 2) ^ 2 + C 0 * X 0 ^ 3 + C 0 * X 0 ^ 4 := by
    simp; ring
  have e2 : (X 0 + X 0 + C a * X 0 * X 0) ^ 2 = C 4 * X (0 : Fin 2) ^ 2 + C (4*a) * X 0 ^ 3 + C (a^2) * X 0 ^ 4 := by
    simp only [map_mul, map_ofNat, map_pow]; ring
  have e4 : C t * (X 0 + C b * X 0 ^ 2) * (X 0 + C b * X 0 ^ 2) = C t * X (0 : Fin 2) ^ 2 + C (2*t*b) * X 0 ^ 3 + C (t*b^2) * X 0 ^ 4 := by
    simp only [map_mul, map_ofNat, map_pow]; ring
  rw [e2, e1, e4, cx, cx, cx] at key
  simp [coeff_X_pow] at key
  have hv : v1 2 = lawCoeff 2 (0,0) := by
    simp [v1, nSeries, law, Finset.sum_range_one]
    have e5 : C (lawCoeff 2 (0, 0)) * X 0 * X 0 = C (lawCoeff 2 (0, 0)) * X (0 : Fin 2) ^ 2 + C 0 * X 0 ^ 3 + C 0 * X 0 ^ 4 := by
      simp; ring
    rw [e5]
    simp [coeff_X_pow, coeff_C_mul, Finsupp.single_eq_single_iff]
  have hu : IsUnit a := by
    have := v1_unit
    simp only [hv] at this
    exact this.map f
  have hb : phi b = 1/2 := by
    simp [phi, b, coordCoeff]
  have ht : phi t = 1 := by
    simp only [phi, t, bott, IsLocalization.Away.lift]
    rw [IsLocalization.lift_eq]
    simp [bottVar]
  have h0 : phi a = 0 := by
    have : a = t - 2 * b := by linear_combination key
    rw [this, map_sub, map_mul, hb, ht, map_ofNat]; norm_num
  have := hu.map phi
  rw [h0] at this
  exact not_isUnit_zero this
