import OMAStatements.S_mo_207423

private lemma isotropic_iff (u v : ℂ) :
    u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u := by
  have hfactor : (v - Complex.I * u) * (v + Complex.I * u) = u ^ 2 + v ^ 2 := by
    calc
      _ = v ^ 2 - (Complex.I * u) ^ 2 := by ring
      _ = _ := by rw [mul_pow, Complex.I_sq]; ring
  rw [← hfactor, mul_eq_zero, sub_eq_zero, ← sub_neg_eq_add, sub_eq_zero, neg_mul]

private lemma line_eq_level (p d : ℂ × ℂ) (a : ℂ) (hd : d ≠ (0, 0))
    (h : d.1 + a * d.2 = 0) :
    {z | ∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)} =
      {z | z.1 + a * z.2 = p.1 + a * p.2} := by
  have hd₂ : d.2 ≠ 0 := by
    intro hy
    exact hd (Prod.ext (by simpa only [hy, mul_zero, add_zero] using h) hy)
  apply Set.ext
  intro z
  change (∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)) ↔
    z.1 + a * z.2 = p.1 + a * p.2
  constructor
  · rintro ⟨t, rfl⟩
    change p.1 + t * d.1 + a * (p.2 + t * d.2) = p.1 + a * p.2
    linear_combination t * h
  · intro hz
    let t := (z.2 - p.2) / d.2
    have ht : t * d.2 = z.2 - p.2 := div_mul_cancel₀ _ hd₂
    refine ⟨t, Prod.ext ?_ ?_⟩
    · change z.1 = p.1 + t * d.1
      linear_combination hz - t * h + a * ht
    · change z.2 = p.2 + t * d.2
      linear_combination -ht

private lemma level_has_isotropic_direction (a c : ℂ) (ha : a ^ 2 = -1) :
    ∃ p d : ℂ × ℂ, d ≠ (0, 0) ∧ d.1 ^ 2 + d.2 ^ 2 = 0 ∧
      {z | z.1 + a * z.2 = c} = {z | ∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)} := by
  have hd : ((-a, 1) : ℂ × ℂ) ≠ (0, 0) := by simp
  refine ⟨(c, 0), (-a, 1), hd, ?_, ?_⟩
  · change (-a) ^ 2 + (1 : ℂ) ^ 2 = 0
    simp [ha]
  · simpa using (line_eq_level (c, 0) (-a, 1) a hd (by simp)).symm

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  refine ⟨fun u v _ => isotropic_iff u v, ?_⟩
  intro L
  constructor
  · rintro ⟨p, d, hd, hq, rfl⟩
    have hswap : d.2 ^ 2 + d.1 ^ 2 = 0 := by rwa [add_comm]
    rcases (isotropic_iff d.2 d.1).mp hswap with heq | heq
    · have h : d.1 + (-Complex.I) * d.2 = 0 := by rw [heq, neg_mul, add_neg_cancel]
      right
      exact ⟨p.1 - Complex.I * p.2, by
        simpa only [neg_mul, ← sub_eq_add_neg] using line_eq_level p d (-Complex.I) hd h⟩
    · have h : d.1 + Complex.I * d.2 = 0 := by rw [heq, neg_mul, neg_add_cancel]
      exact Or.inl ⟨p.1 + Complex.I * p.2, line_eq_level p d Complex.I hd h⟩
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact level_has_isotropic_direction Complex.I c Complex.I_sq
    · have h : (-Complex.I) ^ 2 = -1 := by simp
      simpa only [neg_mul, ← sub_eq_add_neg] using level_has_isotropic_direction (-Complex.I) c h
