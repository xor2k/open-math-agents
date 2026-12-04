import OMAStatements.S_mo_419300
open OMA.S_mo_419300

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419300.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 (by norm_num) 1 (by norm_num) 1 (by norm_num)
  let u : ℝ → ℝ := fun r => Real.sqrt r - 1
  let v : ℝ → ℝ := fun r => 1 / (2 * Real.sqrt r)
  let w : ℝ → ℝ := fun r => -v r / (2 * r)
  have hu : ContinuousOn u (Set.Icc 0 1) :=
    (Real.continuous_sqrt.sub continuous_const).continuousOn
  have hu1 : u 1 = 0 := by simp [u]
  have hvcont : ContinuousOn v (Set.Ioo 0 1) := by
    apply continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    intro r hr
    have hr0 : 0 < r := hr.1
    change 2 * Real.sqrt r ≠ 0
    positivity
  have hwcont : ContinuousOn w (Set.Ioo 0 1) := by
    apply hvcont.neg.div (continuousOn_const.mul continuousOn_id)
    intro r hr
    have hr0 : 0 < r := hr.1
    change 2 * r ≠ 0
    positivity
  have heq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
        (1 + (1 : ℝ)) * w r + ((2 : ℕ) - (1 : ℝ)) * v r / r = 0 := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
    have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r :=
      Real.hasDerivAt_sqrt hr0.ne'
    refine ⟨hs.sub_const 1, ?_, ?_⟩
    · have hden : 2 * Real.sqrt r ≠ 0 := by positivity
      have hd := (hs.const_mul 2).inv hden
      have hvform : v = fun x : ℝ => (2 * Real.sqrt x)⁻¹ := by
        funext x
        exact one_div _
      have hwform : w r = -(2 * (1 / (2 * Real.sqrt r))) / (2 * Real.sqrt r) ^ 2 := by
        dsimp [w, v]
        rw [show 2 * r = 2 * (Real.sqrt r)^2 by rw [Real.sq_sqrt hr0.le]]
        field_simp [hs0.ne']
        <;> ring
      rw [hvform, hwform]
      exact hd
    · push_cast
      dsimp [w]
      field_simp [hr0.ne']
      <;> ring
  have hb := hC u v w (fun _ => 0) hu hu1 hwcont heq 0 (by norm_num)
    (by intro r hr; simp) (1 / 2) (by constructor <;> norm_num)
  have hp : 0 < v (1 / 2) := by
    dsimp [v]
    positivity
  simp only [mul_zero] at hb
  exact (not_lt_of_ge hb) (abs_pos.mpr hp.ne')
