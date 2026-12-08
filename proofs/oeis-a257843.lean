import OMAStatements.S_oeis_a257843

namespace OMA_Helpers

open OMA.S_oeis_a257843

private theorem solution_constraints {a b c : ℕ} (h : Sol 89 a b c) :
    23 ≤ a ∧ a ≤ 66 ∧
    0 < (4 : ℤ) * a * b - 89 * b - 89 * a ∧
    ((4 : ℤ) * a * b - 89 * b - 89 * a) * c = 89 * a * b := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcQ : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have habQ : (a : ℚ) < b := by exact_mod_cast hab
  have hacQ : (a : ℚ) < c := by exact_mod_cast (show a < c by omega)
  have hlow : (1 : ℚ) / a < 4 / 89 := by
    linarith [one_div_pos.mpr hbQ, one_div_pos.mpr hcQ]
  have hhigh : (4 : ℚ) / 89 < 3 / a := by
    rw [← mul_one_div (3 : ℚ) (a : ℚ)]
    linarith [one_div_lt_one_div_of_lt haQ habQ, one_div_lt_one_div_of_lt haQ hacQ]
  have hln : 89 < 4 * a := by
    have hh := (div_lt_iff₀ haQ).mp hlow
    exact_mod_cast (show (89 : ℚ) < 4 * a by linarith)
  have hun : 4 * a < 267 := by
    have hh := (lt_div_iff₀ haQ).mp hhigh
    exact_mod_cast (show (4 : ℚ) * a < 267 by linarith)
  have hpQ : ((4 : ℚ) * a * b - 89 * b - 89 * a) * c = 89 * a * b := by
    field_simp [haQ.ne', hbQ.ne', hcQ.ne'] at he
    linear_combination he
  have hp : ((4 : ℤ) * a * b - 89 * b - 89 * a) * c = 89 * a * b := by
    exact_mod_cast hpQ
  refine ⟨by omega, by omega, ?_, hp⟩
  by_contra! h
  have hnon := mul_nonpos_of_nonpos_of_nonneg h (show (0 : ℤ) ≤ c by positivity)
  have hpos : (0 : ℤ) < 89 * (a : ℤ) * b := by
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    have hbZ : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
    positivity
  omega

private theorem large_bounds (a b : ℕ) (ha : 23 ≤ a) (ha' : a ≤ 66)
    (hlo : 0 < (4 : ℤ) * a * b - 89 * b - 89 * a)
    (hhi : ((4 : ℤ) * a * b - 89 * b - 89 * a) * 108937 ≤ 89 * a * b) :
    a = 23 ∧ 683 ≤ b ∧ b ≤ 686 := by
  interval_cases a <;> norm_num at hlo hhi ⊢ <;> omega

private theorem lex_min {a b c : ℕ} (h : Sol 89 a b c) :
    LexLE 23 690 61410 a b c := by
  obtain ⟨ha, _, hd, hp⟩ := solution_constraints h
  rcases eq_or_lt_of_le ha with rfl | ha
  · right
    refine ⟨rfl, ?_⟩
    by_cases hb : 690 < b
    · exact Or.inl hb
    · have hbl : 683 ≤ b := by
        norm_num at hd
        omega
      interval_cases b <;> norm_num at hp <;> omega
  · exact Or.inl ha

private theorem z_max {a b c : ℕ} (h : Sol 89 a b c) : c ≤ 108936 := by
  by_contra! hc
  obtain ⟨ha, ha', hd, hp⟩ := solution_constraints h
  have hcZ : (108937 : ℤ) ≤ c := by exact_mod_cast (show 108937 ≤ c by omega)
  have hh := mul_le_mul_of_nonneg_left hcZ hd.le
  rw [hp] at hh
  obtain ⟨rfl, hbl, hbu⟩ := large_bounds a b ha ha' hd hh
  interval_cases b <;> norm_num at hp <;> omega

end OMA_Helpers

open OMA.S_oeis_a257843 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have h₁ : Sol 89 23 690 61410 ∧ ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c :=
    ⟨by norm_num [Sol], fun _ _ _ => OMA_Helpers.lex_min⟩
  have h₂ : Sol 89 24 306 108936 ∧ ∀ a b c, Sol 89 a b c → c ≤ 108936 :=
    ⟨by norm_num [Sol], fun _ _ _ => OMA_Helpers.z_max⟩
  exact ⟨h₁, h₂, 23, 690, 61410, 24, 306, 108936, h₁, h₂, by decide⟩
