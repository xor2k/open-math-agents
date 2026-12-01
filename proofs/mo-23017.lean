import OMAStatements.S_mo_23017

namespace OMA.P_mo_23017

open S_mo_23017 Real

private noncomputable def curve (height : ℝ → ℝ) (t : ℝ) : V := ![cos t, sin t, height t]

private theorem contDiff_curve {height : ℝ → ℝ} (h : ContDiff ℝ 2 height) :
    ContDiff ℝ 2 (curve height) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_cos
  · exact contDiff_sin
  · exact h

private theorem hasDerivAt_triple {f g h : ℝ → ℝ} {a b c t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hh : HasDerivAt h c t) :
    HasDerivAt (fun s => (![f s, g s, h s] : V)) ![a, b, c] t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private theorem deriv_curve {height : ℝ → ℝ} {speed t : ℝ}
    (h : HasDerivAt height speed t) :
    deriv (curve height) t = ![-sin t, cos t, speed] :=
  (hasDerivAt_triple (hasDerivAt_cos t) (hasDerivAt_sin t) h).deriv

private theorem deriv_velocity (speed t : ℝ) :
    deriv (fun s => (![-sin s, cos s, speed] : V)) t = ![-cos t, -sin t, 0] :=
  (hasDerivAt_triple (hasDerivAt_sin t).neg (hasDerivAt_cos t)
    (hasDerivAt_const t speed)).deriv

private theorem latitude :
    ∃ (a c : ℝ) (r : ℝ → V), 0 < a ∧ 0 < c ∧ a ≠ c ∧
      ContDiff ℝ 2 r ∧ (∀ t, quad a a c (r t) = 1) ∧
      (∀ t, deriv r t ≠ 0) ∧ (∀ t, principal a a c (r t) (deriv r t)) ∧
      ¬ Geod a a c r := by
  have velocity : deriv (curve (fun _ => 1)) = fun t => ![-sin t, cos t, 0] :=
    funext fun t => deriv_curve (hasDerivAt_const t 1)
  refine ⟨1 / 4, 3 / 4, curve (fun _ => 1), by norm_num, by norm_num, by norm_num,
    contDiff_curve contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [quad, curve]
    linarith only [sin_sq_add_cos_sq t]
  · intro t h
    rw [velocity] at h
    have hsin := congrFun h 0
    have hcos := congrFun h 1
    simp at hsin hcos
    simpa [hsin, hcos] using sin_sq_add_cos_sq t
  · intro t
    rw [velocity]
    refine ⟨1 / 4, 0, ?_⟩
    ext i
    fin_cases i <;> simp [normal, smul_eq_mul]
  · intro geod
    obtain ⟨k, l, h⟩ := geod 0
    rw [velocity, deriv_velocity] at h
    have hx := congrFun h 0
    have hz := congrFun h 2
    norm_num [normal, curve, Pi.smul_apply, smul_eq_mul] at hx
    change (0 : ℝ) = k * 0 + l * ((3 / 4) * 1) at hz
    norm_num at hz
    linarith only [hx, hz]

private theorem helix :
    ∃ (r : ℝ → V), ContDiff ℝ 2 r ∧ (∀ t, quad 1 1 0 (r t) = 1) ∧
      (∀ t, deriv r t ≠ 0) ∧ Geod 1 1 0 r ∧
      ∀ t, ¬ principal 1 1 0 (r t) (deriv r t) := by
  have velocity : deriv (curve id) = fun t => ![-sin t, cos t, 1] :=
    funext fun t => deriv_curve (hasDerivAt_id t)
  refine ⟨curve id, contDiff_curve contDiff_id, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [quad, curve, cos_sq_add_sin_sq]
  · intro t h
    rw [velocity] at h
    have hz := congrFun h 2
    simp at hz
  · intro t
    refine ⟨0, -1, ?_⟩
    rw [velocity, deriv_velocity]
    ext i
    fin_cases i <;> simp [normal, curve]
  · intro t hp
    obtain ⟨k, l, h⟩ := hp
    rw [velocity] at h
    have hk : k = 0 := by
      simpa [normal, Pi.smul_apply, smul_eq_mul, eq_comm] using congrFun h 2
    have hx := congrFun h 0
    have hy := congrFun h 1
    simp [normal, curve, smul_eq_mul, hk] at hx hy
    have hzero : sin t ^ 2 + cos t ^ 2 = 0 := by
      linear_combination -sin t * hx + cos t * hy
    linarith only [hzero, sin_sq_add_cos_sq t]

end OMA.P_mo_23017

theorem OMA.solution : type_of% @OMA.S_mo_23017.main :=
  ⟨OMA.P_mo_23017.latitude, OMA.P_mo_23017.helix⟩
