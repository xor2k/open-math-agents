import OMAStatements.S_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

private theorem horizontal_sq_add_height_le_one {k : ℤ} {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ starSphere k) : (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 := by
  rcases hp with ⟨_, heq⟩
  have hsq : ((p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2) ^ 2 ≤ 1 ^ 2 := by
    calc
      _ ≤ _ + (p.2.2.1 - 4 * (k : ℝ) * p.2.1) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := heq.trans (one_pow _).symm
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq zero_le_one)

private theorem horizontal_bound {k : ℤ} {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ starSphere k) : |p.1 + 2 * (k : ℝ)| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  have hu : 0 ≤ p.2.2.2 := hp.1
  linarith only [horizontal_sq_add_height_le_one hp, sq_nonneg p.2.1, hu]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · intro k hk
    apply Set.disjoint_left.mpr
    intro p hp₀ hpk
    have h₀ : |p.1| ≤ 1 := by simpa using horizontal_bound hp₀
    have h := abs_le.mp (horizontal_bound hpk)
    have hkReal : |(k : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [(abs_le.mp h₀).2, h.1],
       by linarith only [(abs_le.mp h₀).1, h.2]⟩
    have hkInt : |k| ≤ 1 := by exact_mod_cast hkReal
    omega
  · apply Set.ext
    intro p
    constructor
    · rintro ⟨hp₀, hp₁⟩
      rcases p with ⟨x, y, t, u⟩
      have h₀ : |x| ≤ 1 := by simpa using horizontal_bound hp₀
      have h₁ : |x + 2| ≤ 1 := by simpa using horizontal_bound hp₁
      have hx : x = -1 := by linarith only [(abs_le.mp h₀).1, (abs_le.mp h₁).2]
      subst x
      have hsum : 1 + y ^ 2 + u ≤ 1 := by
        simpa using horizontal_sq_add_height_le_one hp₀
      rcases hp₀ with ⟨hu, heq⟩
      change 0 ≤ u at hu
      have hySq : y ^ 2 = 0 := by linarith only [hsum, hu, sq_nonneg y]
      have hy : y = 0 := eq_zero_of_pow_eq_zero hySq
      have hu' : u = 0 := by linarith only [hsum, hu, sq_nonneg y]
      subst y
      subst u
      norm_num at heq
      subst t
      rfl
    · rintro rfl
      norm_num [starSphere]
