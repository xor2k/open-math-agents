import OMAStatements.S_arxiv_2607_08473

open OMA.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  constructor
  · let edge₂ := (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
        ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z)
    let edge₃ := x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z)
    change (x * y ^ 2 * z = 1 ∧ edge₂ = 1 ∧ edge₃ = 1) ↔ _
    have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hy' : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
    have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hthird : edge₃ = 1 ↔ x * z - x + y - z = 0 := by
      have h : edge₃ = (x - 1) * (z - 1) / (1 - y) := by
        dsimp [edge₃]
        field_simp [hx, hz, hy']
      rw [h, div_eq_iff hy', one_mul]
      constructor <;> intro he <;> linear_combination he
    constructor
    · rintro ⟨hfirst, _, h₃⟩
      exact ⟨hfirst, hthird.mp h₃⟩
    · rintro ⟨hfirst, hshape⟩
      have h₃ := hthird.mpr hshape
      have hprod : (x * y ^ 2 * z) * edge₂ * edge₃ = 1 := by
        dsimp [edge₂, edge₃]
        field_simp [hx, hy, hz, hx', hy', hz']
        ring
      rw [hfirst, h₃, one_mul, mul_one] at hprod
      exact ⟨hfirst, hprod, h₃⟩
  · intro hfirst hshape a b haz hay hax
    have ha : a = 0 := by
      by_contra ha
      have hzEq : a * z * (y - 2 * x * (z - 1)) = 0 := by
        linear_combination haz - (z - 1) * hay
      have hxEq : a * x * (y - 2 * z * (x - 1)) = 0 := by
        linear_combination hax - (x - 1) * hay
      have hyz := (mul_eq_zero.mp hzEq).resolve_left (mul_ne_zero ha hz)
      have hyx := (mul_eq_zero.mp hxEq).resolve_left (mul_ne_zero ha hx)
      have hdiff : 2 * (x - z) = 0 := by
        linear_combination hyz - hyx
      have heq : x = z := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
      subst z
      have hxroot : x * (3 * x - 4) = 0 := by
        linear_combination hshape - hyz
      have hxval : x = 4 / 3 := by
        apply (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).2
        linear_combination (mul_eq_zero.mp hxroot).resolve_left hx
      have hyval : y = 8 / 9 := by
        rw [hxval] at hyz
        linear_combination hyz
      norm_num [hxval, hyval] at hfirst
    exact ⟨ha, by simpa [ha] using hay⟩
