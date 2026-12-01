import OMAStatements.S_arxiv_2503_12231

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α₁ α₂ h x
  let F (t : ℝ) : ℂ := ((c : ℂ) ^ 2 - α₁) * deriv φ t - α₂ / 3 * (deriv φ t) ^ 3
  let slope := SchwartzMap.derivCLM ℝ ℂ φ
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have hs : HasDerivAt (deriv φ) (deriv (deriv φ) t) t := slope.hasDerivAt t
    have hpoly : HasDerivAt F (((c : ℂ) ^ 2 - α₁) * deriv (deriv φ) t -
        α₂ / 3 * ((3 : ℂ) * (deriv φ t) ^ 2 * deriv (deriv φ) t)) t :=
      (hs.const_mul ((c : ℂ) ^ 2 - α₁)).sub ((hs.pow 3).const_mul (α₂ / 3))
    have hcubic : α₂ / 3 * ((3 : ℂ) * (deriv φ t) ^ 2 * deriv (deriv φ) t) =
        α₂ * (deriv φ t) ^ 2 * deriv (deriv φ) t := by ring
    rwa [hcubic, h t] at hpoly
  have hconst (t : ℝ) : F t = F x :=
    is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t x
  have hs : Tendsto (deriv φ) (cocompact ℝ) (𝓝 0) := slope.tendsto_cocompact
  have hzero : Tendsto F (cocompact ℝ) (𝓝 0) := by
    simpa [F] using (hs.const_mul ((c : ℂ) ^ 2 - α₁)).sub ((hs.pow 3).const_mul (α₂ / 3))
  exact tendsto_const_nhds_iff.mp (hzero.congr hconst)
