import OMAStatements.S_mo_316819

/-!
Source: https://mathoverflow.net/questions/316819
Credit: @Kay0k1

Six-dimensional cup-product test in rank two. For a symmetric integral triple form, a nonsingular real Lefschetz pairing forces one of three explicit integral classes to have nonsingular pairing and one of four to have nonzero cube. This rules out two elementary obstructions in that case, without deciding projective realization.
-/

open OMA.S_mo_316819

theorem OMA.solution : type_of% @OMA.S_mo_316819.main := by
  rintro a b c d ⟨x,y,h⟩
  have det : a*c-b^2 ≠ 0 ∨ b*d-c^2 ≠ 0 ∨ (a+b)*(c+d)-(b+c)^2 ≠ 0 := by
    by_contra! hz
    obtain ⟨h₁,h₂,h₃⟩ := hz
    have e₁ : (a:ℝ)*c-b^2 = 0 := by exact_mod_cast h₁
    have e₂ : (b:ℝ)*d-c^2 = 0 := by exact_mod_cast h₂
    have e₃ : ((a:ℝ)+b)*(c+d)-(b+c)^2 = 0 := by exact_mod_cast h₃
    apply h
    linear_combination (x^2-x*y)*e₁ + (y^2-x*y)*e₂ + x*y*e₃
  refine ⟨det, ?_⟩
  by_contra! hz
  obtain ⟨ha,hd,hp,hm⟩ := hz
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  simp [ha,hb,hc,hd] at det
