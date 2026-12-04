import OMAStatements.S_mo_337573

open OMA.S_mo_337573

theorem OMA.solution : type_of% @OMA.S_mo_337573.main := by
  intro ψ lam hlam _ _ hψ hψ' s1 s2 ξ1 ξ2 _ _ hξ1 hξ2
  let f : ℝ → ℝ := fun t => (ξ1 t)^2 - (ξ2 t)^2
  let g : ℝ → ℝ := fun t =>
    2 * Real.log lam *
      (ψ (r2 s1 s2 t) * ((ξ1 t)^2 + (ξ2 t)^2) +
        2 * deriv ψ (r2 s1 s2 t) * (s1 t * ξ1 t + s2 t * ξ2 t)^2)
  have hfg (t : ℝ) : HasDerivAt f (g t) t := by
    have h := ((hξ1 t).pow 2).sub ((hξ2 t).pow 2)
    change HasDerivAt f _ t at h
    convert h using 1
    dsimp [g]
    norm_num
    ring
  have hg (t : ℝ) : 0 ≤ g t := by
    dsimp [g]
    have hlog := Real.log_pos hlam
    have hp := hψ (r2 s1 s2 t)
    have hdp := hψ' (r2 s1 s2 t)
    positivity
  have hf : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hfg t).differentiableAt
    · intro t
      rw [(hfg t).deriv]
      exact hg t
  constructor
  · intro h t ht
    have hmono := hf ht
    change (ξ1 0)^2 - (ξ2 0)^2 ≤ (ξ1 t)^2 - (ξ2 t)^2 at hmono
    have hsq : (ξ2 0)^2 ≤ (ξ1 0)^2 := sq_le_sq.mpr h
    exact sq_le_sq.mp (by linarith)
  · intro h t ht
    have hmono := hf ht
    change (ξ1 t)^2 - (ξ2 t)^2 ≤ (ξ1 0)^2 - (ξ2 0)^2 at hmono
    have hsq : (ξ1 0)^2 ≤ (ξ2 0)^2 := sq_le_sq.mpr h
    exact sq_le_sq.mp (by linarith)
