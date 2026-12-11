import OMAStatements.S_mo_418911

namespace OMAHelper
open Polynomial

theorem cub {K : Type*} [Field K] [IsAlgClosed K] (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ r : K, P.a * r^3 + P.b * r^2 + P.c * r + P.d = 0 ∧ 3 * P.a * r^2 + 2 * P.b * r + P.c = 0 := by
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id K) ha).1 (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots ha h3
  have hc := Cubic.c_eq_three_roots ha h3
  have hdd := Cubic.d_eq_three_roots ha h3
  have he := Cubic.discr_eq_prod_three_roots ha h3
  simp only [RingHom.id_apply] at hb hc hdd he
  rw [hd] at he
  have : (x - y) * (x - z) * (y - z) = 0 := by
    have h1 := pow_eq_zero_iff (two_ne_zero) |>.1 he.symm
    have h2 : P.a * P.a ≠ 0 := mul_ne_zero ha ha
    have h1' : (P.a * P.a) * ((x - y) * (x - z) * (y - z)) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h1').resolve_left h2
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · refine ⟨x, ?_, ?_⟩
      · rw [hb, hc, hdd]; have : y = x := by linear_combination -h
        subst this; ring
      · rw [hb, hc]; have : y = x := by linear_combination -h
        subst this; ring
    · refine ⟨x, ?_, ?_⟩
      · rw [hb, hc, hdd]; have : z = x := by linear_combination -h
        subst this; ring
      · rw [hb, hc]; have : z = x := by linear_combination -h
        subst this; ring
  · refine ⟨y, ?_, ?_⟩
    · rw [hb, hc, hdd]; have : z = y := by linear_combination -h
      subst this; ring
    · rw [hb, hc]; have : z = y := by linear_combination -h
      subst this; ring

theorem sing {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (hΔ : W.Δ = 0) :
    ∃ x y, W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at hΔ
  simp only [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff',
    not_and, not_or, not_not]
  by_cases h2 : (2 : K) = 0
  · by_cases h1 : a₁ = 0
    · subst h1
      have h3 : a₃ ^ 4 = 0 := by
        linear_combination hΔ + (8*a₂^3*a₃^2 + 32*a₂^3*a₆ - 8*a₂^2*a₄^2 - 36*a₂*a₃^2*a₄ - 144*a₂*a₄*a₆ + 14*a₃^4 + 108*a₃^2*a₆ + 32*a₄^3 + 216*a₆^2) * h2
      have h3' : a₃ = 0 := pow_eq_zero_iff (by norm_num) |>.1 h3
      subst h3'
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a₄ (n := 2) (by norm_num)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3 + a₂*x^2 + a₄*x + a₆) (n := 2) (by norm_num)
      refine ⟨x, y, ?_, fun _ => ⟨?_, ?_⟩⟩
      · linear_combination hy
      · linear_combination (-2 * x^2 - a₂ * x) * h2 + hx
      · linear_combination y * h2
    · set x := a₃ / a₁ with hxdef
      have hx : a₁ * x = a₃ := by rw [hxdef]; field_simp
      set y := (x^2 + a₄) / a₁ with hydef
      have hy : a₄ = a₁ * y - x^2 := by rw [hydef]; field_simp; ring
      clear_value x y
      subst hx hy
      have key : a₁^6 * (y ^ 2 + a₁ * x * y + a₁ * x * y - (x ^ 3 + a₂ * x ^ 2 + (a₁ * y - x^2) * x + a₆)) = 0 := by
        linear_combination hΔ + (-4*a₁^5*a₂*x*y + 16*a₁^5*x^2*y + 4*a₁^4*a₂^2*x^2 + 6*a₁^4*a₂*a₆ - 14*a₁^4*a₂*x^3 - 4*a₁^4*a₂*y^2 - 18*a₁^4*a₆*x - 2*a₁^4*x^4 + 48*a₁^4*x*y^2 - 8*a₁^3*a₂^2*x*y - 28*a₁^3*a₂*x^2*y - 36*a₁^3*a₆*y - 96*a₁^3*x^3*y + 32*a₁^3*y^3 + 8*a₁^2*a₂^3*x^2 + 24*a₁^2*a₂^2*a₆ + 8*a₁^2*a₂^2*x^3 - 8*a₁^2*a₂^2*y^2 - 72*a₁^2*a₂*a₆*x + 32*a₁^2*a₂*x^4 + 144*a₁^2*a₆*x^2 + 48*a₁^2*x^5 - 96*a₁^2*x^2*y^2 + 16*a₁*a₂^2*x^2*y - 144*a₁*a₂*a₆*y + 96*a₁*x^4*y + 32*a₂^3*a₆ - 8*a₂^2*x^4 + 144*a₂*a₆*x^2 + 216*a₆^2 - 32*x^6) * h2
      refine ⟨x, y, ?_, fun _ => ⟨?_, ?_⟩⟩
      · exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ h1)
      · linear_combination (-x^2 - a₂ * x) * h2
      · linear_combination (y + a₁ * x) * h2
  · let P : Cubic K := ⟨4, a₁^2 + 4*a₂, 2*(2*a₄ + a₁*a₃), a₃^2 + 4*a₆⟩
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hd : P.discr = 0 := by
      simp only [Cubic.discr, P]
      linear_combination 16 * hΔ
    obtain ⟨r, hr1, hr2⟩ := cub P h4 hd
    simp only [P] at hr1 hr2
    refine ⟨r, -(a₁ * r + a₃) / 2, ?_, fun _ => ⟨?_, ?_⟩⟩
    · field_simp
      linear_combination (-1 : K) * hr1
    · field_simp
      apply mul_left_cancel₀ h2
      linear_combination (-1 : K) * hr2
    · field_simp
      ring

end OMAHelper

open OMAHelper in
theorem OMA.solution : type_of% @OMA.S_mo_418911.main := by
  intro p _ _ W hW
  by_contra h
  have hr : IsLocalRing.residue (PadicComplexInt p) W.Δ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one]
    exact h
  have hΔ : (OMA.S_mo_418911.geometricReduction p W).Δ = 0 := by
    rw [OMA.S_mo_418911.geometricReduction, WeierstrassCurve.map_Δ, RingHom.comp_apply, hr, map_zero]
  obtain ⟨x, y, hxy, hns⟩ := sing _ hΔ
  exact hns (hW.1 x y hxy)
