import OMAStatements.S_mo_226510
open OMA.S_mo_226510

lemma mo226510_cos_deriv (t : ℝ) :
    deriv (fun s : ℝ => Real.cos (2 * s)) t = -2 * Real.sin (2 * t) := by
  convert (((hasDerivAt_id t).const_mul (2 : ℝ)).cos).deriv using 1 <;> dsimp <;> ring

lemma mo226510_sin_deriv (t : ℝ) :
    deriv (fun s : ℝ => Real.sin (2 * s)) t = 2 * Real.cos (2 * t) := by
  convert (((hasDerivAt_id t).const_mul (2 : ℝ)).sin).deriv using 1 <;> dsimp <;> ring

lemma mo226510_cos_deriv_two (t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.cos (2 * s))) t = -4 * Real.cos (2 * t) := by
  rw [show deriv (fun s : ℝ => Real.cos (2 * s)) =
      (fun s => -2 * Real.sin (2 * s)) from funext mo226510_cos_deriv]
  convert ((((hasDerivAt_id t).const_mul (2 : ℝ)).sin).const_mul (-2 : ℝ)).deriv
    using 1 <;> dsimp <;> ring

lemma mo226510_sin_deriv_two (t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.sin (2 * s))) t = -4 * Real.sin (2 * t) := by
  rw [show deriv (fun s : ℝ => Real.sin (2 * s)) =
      (fun s => 2 * Real.cos (2 * s)) from funext mo226510_sin_deriv]
  convert ((((hasDerivAt_id t).const_mul (2 : ℝ)).cos).const_mul (2 : ℝ)).deriv
    using 1 <;> dsimp <;> ring

lemma mo226510_u_deriv_two (t : ℝ) :
    deriv (deriv Real.cos) t = -Real.cos t := by
  rw [show deriv Real.cos = (fun s => -Real.sin s) from
    funext fun s => (Real.hasDerivAt_cos s).deriv]
  exact ((Real.hasDerivAt_sin t).neg).deriv

theorem OMA.solution : type_of% @OMA.S_mo_226510.main := by
  let F : Fin 3 → ℝ → ℝ :=
    ![fun t => Real.cos (2 * t), fun t => Real.sin (2 * t), fun _ => 0]
  refine ⟨F, 4, Real.cos, 1 / 4, by norm_num, ?_, ?_, ?_, ?_,
    Real.cos_add_two_pi, Real.contDiff_cos, ⟨0, by simp⟩, by norm_num, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · change Function.Periodic (fun t : ℝ => Real.cos (2 * t)) (2 * Real.pi) ∧ _
      constructor
      · intro t
        change Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t)
        rw [show 2 * (t + 2 * Real.pi) = (2 * t + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi]
      · change ContDiff ℝ ⊤ (fun t : ℝ => Real.cos (2 * t))
        fun_prop
    · change Function.Periodic (fun t : ℝ => Real.sin (2 * t)) (2 * Real.pi) ∧ _
      constructor
      · intro t
        change Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t)
        rw [show 2 * (t + 2 * Real.pi) = (2 * t + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_two_pi]
      · change ContDiff ℝ ⊤ (fun t : ℝ => Real.sin (2 * t))
        fun_prop
    · change Function.Periodic (fun _ : ℝ => (0 : ℝ)) (2 * Real.pi) ∧ _
      exact ⟨fun _ => rfl, contDiff_const⟩
  · intro t
    rw [Fin.sum_univ_three]
    change Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2 + 0 ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  · intro t
    rw [Fin.sum_univ_three]
    change (deriv (fun s : ℝ => Real.cos (2 * s)) t) ^ 2 +
      (deriv (fun s : ℝ => Real.sin (2 * s)) t) ^ 2 +
      (deriv (fun _ : ℝ => (0 : ℝ)) t) ^ 2 = 4
    rw [mo226510_cos_deriv, mo226510_sin_deriv, deriv_const]
    nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  · intro i t
    fin_cases i
    · change deriv (deriv (fun s : ℝ => Real.cos (2 * s))) t + 4 * Real.cos (2 * t) = 0
      rw [mo226510_cos_deriv_two]
      ring
    · change deriv (deriv (fun s : ℝ => Real.sin (2 * s))) t + 4 * Real.sin (2 * t) = 0
      rw [mo226510_sin_deriv_two]
      ring
    · change deriv (deriv (fun _ : ℝ => (0 : ℝ))) t + 4 * 0 = 0
      simp
  · intro t
    rw [mo226510_u_deriv_two]
    ring
