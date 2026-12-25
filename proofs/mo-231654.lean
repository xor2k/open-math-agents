import OMAStatements.S_mo_231654
import Mathlib

open OMA.S_mo_231654

theorem OMA.solution : type_of% @OMA.S_mo_231654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ u v hv
    classical
    let g := EuclideanDomain.gcd u v
    have hg0 : g ≠ 0 := fun h0 => hv (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    let u0 := u / g
    let v0 := v / g
    have hgu : g * u0 = u := EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left u v)
    have hgv : g * v0 = v := EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right u v)
    have hv0_ne : v0 ≠ 0 := fun h0 => hv (by rw [← hgv, h0, mul_zero])
    let c := v0.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0_ne
    let u' := Polynomial.C c⁻¹ * u0
    let v' := Polynomial.C c⁻¹ * v0
    have hmon : v'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hc
    have hcop0 : IsCoprime u0 v0 := by
      have hbez : u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v = g :=
        (EuclideanDomain.gcd_eq_gcd_ab u v).symm
      refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (EuclideanDomain.gcdA u v * u0 + EuclideanDomain.gcdB u v * v0)
          = (g * u0) * EuclideanDomain.gcdA u v + (g * v0) * EuclideanDomain.gcdB u v := by ring
        _ = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v := by rw [hgu, hgv]
        _ = g * 1 := by rw [hbez, mul_one]
    have hcop : IsCoprime u' v' := by
      obtain ⟨a, b, hab⟩ := hcop0
      refine ⟨Polynomial.C c * a, Polynomial.C c * b, ?_⟩
      calc Polynomial.C c * a * (Polynomial.C c⁻¹ * u0) +
              Polynomial.C c * b * (Polynomial.C c⁻¹ * v0)
          = (Polynomial.C c * Polynomial.C c⁻¹) * (a * u0 + b * v0) := by ring
        _ = Polynomial.C (c * c⁻¹) * 1 := by rw [← map_mul, hab]
        _ = 1 := by rw [mul_inv_cancel₀ hc, map_one, mul_one]
    have heq : u * v' = u' * v := by
      calc u * (Polynomial.C c⁻¹ * v0) = Polynomial.C c⁻¹ * (g * u0 * v0) := by rw [hgu]; ring
        _ = (Polynomial.C c⁻¹ * u0) * (g * v0) := by ring
        _ = u' * v := by rw [hgv]
    refine ⟨(u', v'), ⟨hmon, hcop, heq⟩, ?_⟩
    rintro ⟨u1, v1⟩ ⟨hmon1, hcop1, heq1⟩
    have hcross : u1 * v' = u' * v1 := by
      apply mul_right_cancel₀ hv
      calc (u1 * v') * v = (u1 * v) * v' := by ring
        _ = (u * v1) * v' := by rw [← heq1]
        _ = (u * v') * v1 := by ring
        _ = (u' * v) * v1 := by rw [heq]
        _ = (u' * v1) * v := by ring
    have hdvd1 : v1 ∣ v' := hcop1.symm.dvd_of_dvd_mul_left ⟨u', by linear_combination hcross⟩
    have hdvd2 : v' ∣ v1 := hcop.symm.dvd_of_dvd_mul_left ⟨u1, by linear_combination -hcross⟩
    have hassoc : Associated v1 v' := associated_of_dvd_dvd hdvd1 hdvd2
    have hv_eq : v1 = v' := Polynomial.eq_of_monic_of_associated hmon1 hmon hassoc
    have hu_eq : u1 = u' := by
      apply mul_right_cancel₀ hmon.ne_zero
      rw [hcross, hv_eq]
    exact Prod.ext hu_eq hv_eq
  · intro K L _ _ _ y hy a1 b1 a2 b2 heq
    haveI : Nontrivial L := ⟨⟨algebraMap K L 0, y, hy 0⟩⟩
    by_cases hb : b1 = b2
    · subst hb
      have hsub : algebraMap K L a1 = algebraMap K L a2 := add_right_cancel heq
      exact ⟨(algebraMap K L).injective hsub, rfl⟩
    · exfalso
      have hsub : algebraMap K L (b1 - b2) * y = algebraMap K L (a2 - a1) := by
        simp only [map_sub, sub_mul]
        have := congrArg (fun z => z - algebraMap K L a1 - algebraMap K L b2 * y) heq
        calc algebraMap K L b1 * y - algebraMap K L b2 * y
            = (algebraMap K L a1 + algebraMap K L b1 * y - algebraMap K L a1 -
                algebraMap K L b2 * y) := by abel
          _ = (algebraMap K L a2 + algebraMap K L b2 * y - algebraMap K L a1 -
                algebraMap K L b2 * y) := this
          _ = algebraMap K L a2 - algebraMap K L a1 := by abel
      have hne : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb
      apply hy ((b1 - b2)⁻¹ * (a2 - a1))
      rw [map_mul, ← hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  · intro k _ φ ψ1 ψ2 α β1 β2 x y
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp]
    ring
  · intro k _ a1 a2 a3 a4 a6 x y
    dsimp only
    constructor
    · ring
    · intro h
      unfold onWeierstrass at h ⊢
      linear_combination h
