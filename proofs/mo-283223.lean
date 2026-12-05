import OMAStatements.S_mo_283223

open OMA.S_mo_283223

private theorem ric_formula (a b : ℝ) (u v : V) :
    ric a b u v = -(a / b) * u.1 * v.1 - u.2 * v.2 := by
  simp [ric, curv, conn, bracket]
  ring

-- The two diagonal coefficients along the flow have constant ratio c.
private theorem flow_of_ratio (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Flow (fun t => (c * (b + 2 * t), b + 2 * t)) := by
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  have hbₜ : 0 < b + 2 * t := by linarith
  refine ⟨mul_pos hc hbₜ, hbₜ, ?_⟩
  intro u v
  have hratio : c * (b + 2 * t) / (b + 2 * t) = c :=
    mul_div_cancel_right₀ c hbₜ.ne'
  change HasDerivAt (fun s => c * (b + 2 * s) * u.1 * v.1 + (b + 2 * s) * u.2 * v.2)
    (-2 * ric (c * (b + 2 * t)) (b + 2 * t) u v) t
  rw [ric_formula, hratio]
  have h : HasDerivAt (fun s : ℝ => b + 2 * s) 2 t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).const_add b
  have hmetric :
      HasDerivAt (fun s => c * (b + 2 * s) * u.1 * v.1 + (b + 2 * s) * u.2 * v.2) _ t :=
    (((h.const_mul c).mul_const u.1).mul_const v.1).add ((h.mul_const u.2).mul_const v.2)
  convert hmetric using 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_283223.main := by
  constructor
  · intro a b _ hb u v w
    simp only [metric, conn, bracket]
    field_simp [hb.ne']
    ring
  · refine ⟨fun t => (1 * (1 + 2 * t), 1 + 2 * t),
      fun t => ((1 / 2) * (2 + 2 * t), 2 + 2 * t),
      flow_of_ratio 1 1 one_pos one_pos, flow_of_ratio 2 (1 / 2) (by norm_num) (by norm_num),
      ?_, ?_⟩
    · intro u
      norm_num [metric]
      nlinarith [sq_nonneg u.2]
    · intro h
      have h₁ := h (1, 0)
      norm_num [metric] at h₁
