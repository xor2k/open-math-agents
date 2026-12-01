import OMAStatements.S_mo_373181

open scoped BigOperators

private theorem eq_of_pow_eq_one_of_reduction_eq {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] (red : R →+* F) {n : ℕ} [NeZero n] {x y : R} (hn : IsUnit (n : F))
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hred : red x = red y) : x = y := by
  by_contra hxy
  have hsum : ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) = 0 := by
    have h := geom_sum₂_mul x y n
    rw [hx, hy, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy)
  have hzero : (n : F) * (red y) ^ (n - 1) = 0 := by
    simpa only [map_sum, map_mul, map_pow, hred, geom_sum₂_self, map_zero] using
      congrArg red hsum
  have hyred : (red y) ^ n = 1 := by
    simpa only [map_pow, map_one] using congrArg red hy
  have hyne : red y ≠ 0 := (pow_ne_zero_iff (NeZero.ne n)).mp (hyred.trans_ne one_ne_zero)
  exact (mul_ne_zero hn.ne_zero (pow_ne_zero _ hyne)) hzero

/-- The two automorphisms agree on the primitive root that generates the cyclotomic field. -/
theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ
    hζ hζL hnS hnU hσ hτ hι hredP hredQ hpq
  have pow_eq_one_of_image (z : R) (ρ : L ≃ₐ[ℚ] L) (h : ι z = ρ (ι ζ)) : z ^ n = 1 := by
    apply hι
    rw [map_pow, map_one, h, ← map_pow, hζL.pow_eq_one, map_one]
  have pow_pow_eq_one (k : ℕ) : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  have hzp : zp = ζ ^ p :=
    eq_of_pow_eq_one_of_reduction_eq redP hnS (pow_eq_one_of_image zp σ hσ) (pow_pow_eq_one p)
      (by simpa only [map_pow] using hredP)
  have hzq : zq = ζ ^ q :=
    eq_of_pow_eq_one_of_reduction_eq redQ hnU (pow_eq_one_of_image zq τ hτ) (pow_pow_eq_one q)
      (by simpa only [map_pow] using hredQ)
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζL)
  intro x hx
  have hx' : x = ι ζ := Set.mem_singleton_iff.mp hx
  subst x
  change σ (ι ζ) = τ (ι ζ)
  rw [← hσ, ← hτ, hzp, hzq, pow_eq_pow_of_modEq hpq hζ.pow_eq_one]
