import OMAStatements.S_mo_313176
import Mathlib

namespace OMA.P_mo_313176

open Filter Topology Set

/-- The derivative of the counterexample: about `log t / (2 t)` for large `t`. -/
noncomputable def phi (t : ℝ) : ℝ :=
  Real.log (max t 3) / max t 3 / 2 + Real.exp (-t)

/-- The counterexample `f`, an antiderivative of `phi`. -/
noncomputable def f (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, phi x

/-- The antiderivative of `exp ∘ f` vanishing at `0`. -/
noncomputable def H (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, Real.exp (f x)

lemma three_le_max (t : ℝ) : (3 : ℝ) ≤ max t 3 := le_max_right _ _

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith

lemma phi_continuous : Continuous phi := by
  unfold phi
  have h1 : Continuous fun t : ℝ => max t 3 := continuous_id.max continuous_const
  have h2 : ∀ t : ℝ, max t 3 ≠ 0 := fun t => by
    have := three_le_max t
    linarith
  have h3 : Continuous fun t : ℝ => Real.log (max t 3) := h1.log h2
  exact ((h3.div h1 h2).div_const 2).add (Real.continuous_exp.comp continuous_neg)

lemma phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have h3 := three_le_max t
  have h1 : 0 ≤ Real.log (max t 3) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (max t 3) / max t 3 / 2 := by positivity
  have := Real.exp_pos (-t)
  linarith

lemma phi_strictAnti : StrictAnti phi := by
  intro a b hab
  unfold phi
  have h1 : Real.log (max b 3) / max b 3 ≤ Real.log (max a 3) / max a 3 := by
    apply Real.log_div_self_antitoneOn
    · exact le_trans exp_one_le_three (three_le_max a)
    · exact le_trans exp_one_le_three (three_le_max b)
    · exact max_le_max hab.le le_rfl
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma f_hasDerivAt (t : ℝ) : HasDerivAt f (phi t) t :=
  (phi_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma f_deriv : deriv f = phi := funext fun t => (f_hasDerivAt t).deriv

lemma f_differentiable : Differentiable ℝ f := fun t => (f_hasDerivAt t).differentiableAt

lemma f_strictMono : StrictMono f :=
  strictMono_of_deriv_pos fun t => by rw [f_deriv]; exact phi_pos t

lemma expf_continuous : Continuous fun x => Real.exp (f x) :=
  Real.continuous_exp.comp f_differentiable.continuous

lemma H_hasDerivAt (t : ℝ) : HasDerivAt H (Real.exp (f t)) t :=
  (expf_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma H_deriv : deriv H = fun t => Real.exp (f t) := funext fun t => (H_hasDerivAt t).deriv

lemma H_differentiable : Differentiable ℝ H := fun t => (H_hasDerivAt t).differentiableAt

lemma H_strictMono : StrictMono H :=
  strictMono_of_deriv_pos fun t => by rw [H_deriv]; exact Real.exp_pos _

lemma H_zero : H 0 = 0 := by simp [H]

lemma phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h3 : Tendsto (fun t : ℝ => Real.log t / t / 2 + Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (h1.div_const 2).add h2
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  simp [phi, max_eq_left ht]

lemma mul_phi_tendsto : Tendsto (fun t => t * phi t) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => Real.log t / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h2 : t * phi t = Real.log t / 2 + t * Real.exp (-t) := by
    simp only [phi, max_eq_left ht]
    field_simp
  have h3 : 0 ≤ t * Real.exp (-t) := by positivity
  change Real.log t / 2 ≤ t * phi t
  linarith

/-- The key estimate: `v * phi v ≤ log (v / 2)` for `v ≥ exp 4`. -/
lemma key (v : ℝ) (hv : Real.exp 4 ≤ v) : v * phi v ≤ Real.log (v / 2) := by
  have he : (5 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hv3 : (3 : ℝ) ≤ v := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have h2 : v * phi v = Real.log v / 2 + v * Real.exp (-v) := by
    simp only [phi, max_eq_left hv3]
    field_simp
  have h3 : v * Real.exp (-v) ≤ 1 := by
    have h4 : v ≤ Real.exp v := by
      have := Real.add_one_le_exp v
      linarith
    have h5 : v * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
  have h6 : (4 : ℝ) ≤ Real.log v := by
    have := Real.log_le_log (Real.exp_pos 4) hv
    rwa [Real.log_exp] at this
  have h7 : Real.log (v / 2) = Real.log v - Real.log 2 :=
    Real.log_div hv0.ne' (by norm_num)
  have h8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [h2, h7]
  linarith

/-- For large `u` the value `H (3 u / 4)` already exceeds `exp (f u)`. -/
lemma main_ineq (u : ℝ) (hu : 2 * Real.exp 4 ≤ u) : Real.exp (f u) ≤ H (3 * u / 4) := by
  have he : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  have hu0 : (0 : ℝ) < u := by linarith
  -- growth of f between u / 2 and u
  have h1 : f u - f (u / 2) ≤ phi (u / 2) * (u - u / 2) := by
    apply (convex_Ici (u / 2)).image_sub_le_mul_sub_of_deriv_le
      f_differentiable.continuous.continuousOn f_differentiable.differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [f_deriv]
      exact (phi_strictAnti hx).le
    · exact mem_Ici.mpr le_rfl
    · exact mem_Ici.mpr (by linarith)
    · linarith
  have h2 : f u - f (u / 2) ≤ Real.log (u / 4) := by
    have hk := key (u / 2) (by linarith)
    have e1 : phi (u / 2) * (u - u / 2) = u / 2 * phi (u / 2) := by ring
    have e2 : u / 2 / 2 = u / 4 := by ring
    rw [e2] at hk
    linarith
  have h3 : Real.exp (f u) ≤ Real.exp (f (u / 2)) * (u / 4) := by
    have h4 : Real.exp (f u - f (u / 2)) ≤ u / 4 := by
      have := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (by linarith)] at this
    have h5 : Real.exp (f u) = Real.exp (f (u / 2)) * Real.exp (f u - f (u / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  -- growth of H between u / 2 and 3 u / 4
  have h6 : Real.exp (f (u / 2)) * (3 * u / 4 - u / 2) ≤ H (3 * u / 4) - H (u / 2) := by
    apply (convex_Ici (u / 2)).mul_sub_le_image_sub_of_le_deriv
      H_differentiable.continuous.continuousOn H_differentiable.differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [H_deriv]
      exact Real.exp_le_exp.mpr (f_strictMono hx).le
    · exact mem_Ici.mpr le_rfl
    · exact mem_Ici.mpr (by linarith)
    · linarith
  have h7 : 0 ≤ H (u / 2) := by
    have := H_strictMono.monotone (show (0 : ℝ) ≤ u / 2 by linarith)
    rwa [H_zero] at this
  have e3 : Real.exp (f (u / 2)) * (3 * u / 4 - u / 2) = Real.exp (f (u / 2)) * (u / 4) := by
    ring
  linarith

lemma f_zero : f 0 = 0 := by simp [f]

lemma f_tendsto : Tendsto f atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => t * phi t / 2) atTop atTop :=
    mul_phi_tendsto.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have h2 : phi u * (u - u / 2) ≤ f u - f (u / 2) := by
    apply (convex_Iic u).mul_sub_le_image_sub_of_le_deriv
      f_differentiable.continuous.continuousOn f_differentiable.differentiableOn
    · intro x hx
      rw [interior_Iic] at hx
      rw [f_deriv]
      exact (phi_strictAnti hx).le
    · exact mem_Iic.mpr (by linarith)
    · exact mem_Iic.mpr le_rfl
    · linarith
  have h3 : 0 ≤ f (u / 2) := by
    have := f_strictMono.monotone (show (0 : ℝ) ≤ u / 2 by linarith)
    rwa [f_zero] at this
  have e : phi u * (u - u / 2) = u * phi u / 2 := by ring
  change u * phi u / 2 ≤ f u
  linarith

lemma exists_large (s : ℝ) : ∃ u, 2 * Real.exp 4 ≤ u ∧ s ≤ Real.exp (f u) := by
  obtain ⟨u, hu1, hu2⟩ :=
    ((eventually_ge_atTop (2 * Real.exp 4)).and (f_tendsto.eventually_ge_atTop s)).exists
  refine ⟨u, hu1, ?_⟩
  have := Real.add_one_le_exp (f u)
  linarith

lemma exists_Finv (s : ℝ) : ∃ u, 1 ≤ s → Real.exp (f u) = s := by
  by_cases hs : 1 ≤ s
  · obtain ⟨b, -, hb⟩ := exists_large s
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge expf_continuous
      ⟨0, by rw [f_zero, Real.exp_zero]; exact hs⟩ ⟨b, hb⟩
    exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h => absurd h hs⟩

lemma exists_Hinv (s : ℝ) : ∃ t, 1 ≤ s → H t = s := by
  by_cases hs : 1 ≤ s
  · obtain ⟨b, hb1, hb2⟩ := exists_large s
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge H_differentiable.continuous
      ⟨0, by rw [H_zero]; linarith⟩ ⟨3 * b / 4, hb2.trans (main_ineq b hb1)⟩
    exact ⟨t, fun _ => ht⟩
  · exact ⟨0, fun h => absurd h hs⟩

end OMA.P_mo_313176

open Filter Topology Set OMA.P_mo_313176 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := by
  intro h
  have hconc : StrictConcaveOn ℝ Set.univ f :=
    StrictAnti.strictConcaveOn_univ_of_deriv f_differentiable.continuous
      (by rw [f_deriv]; exact phi_strictAnti)
  choose Finv hF using exists_Finv
  choose Hinv hH using exists_Hinv
  have hlim := h f H hconc f_differentiable (fun t => by rw [f_deriv]; exact phi_pos t)
    (by rw [f_deriv]; exact phi_tendsto) (by rw [f_deriv]; exact mul_phi_tendsto)
    H_hasDerivAt Finv Hinv
    ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => hF s hs)
    ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => hH s hs)
  have hev := hlim.eventually (lt_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num))
  obtain ⟨s, hs1, hs2, hs3⟩ := (hev.and ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_gt_atTop (Real.exp (f (2 * Real.exp 4)))))).exists
  have hFs := hF s hs2
  have hHs := hH s hs2
  have hu : 2 * Real.exp 4 < Finv s := by
    by_contra hcon
    have h1 := f_strictMono.monotone (not_lt.mp hcon)
    have h2 := Real.exp_le_exp.mpr h1
    linarith
  have hu0 : (0 : ℝ) < Finv s := by
    have := Real.exp_pos 4
    linarith
  have h3 : H (Hinv s) ≤ H (3 * Finv s / 4) := by
    have h6 := main_ineq _ hu.le
    linarith
  have h4 : Hinv s ≤ 3 * Finv s / 4 := H_strictMono.le_iff_le.mp h3
  have h5 : Hinv s / Finv s ≤ 3 / 4 := by
    rw [div_le_iff₀ hu0]
    linarith
  linarith
