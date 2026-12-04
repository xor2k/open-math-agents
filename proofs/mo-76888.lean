import OMAStatements.S_mo_76888
open OMA.S_mo_76888
open Filter Topology

lemma mo76888_exp_shift (d : ℝ) (hd : d = 1 ∨ d = -1) :
    Complex.exp ((Real.pi : ℂ) * (d : ℂ) * Complex.I) = -1 := by
  rcases hd with rfl | rfl
  · simp [Complex.exp_pi_mul_I]
  · push_cast
    rw [show (Real.pi : ℂ) * (-1) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

lemma mo76888_no_limit (d : ℝ) (hd : d = 1 ∨ d = -1) :
    ¬ ∃ w : ℂ, Tendsto (fun t : ℝ => wave 1 0 (d * t)) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * (d : ℂ) * Complex.I)
  have heq (t : ℝ) : wave 1 0 (d * t) = f t := by
    simp [wave, f, mul_comm (d : ℂ) (t : ℂ)]
  have hf : Tendsto f atTop (𝓝 w) := by
    simpa only [heq] using hw
  have ht : Tendsto (fun t : ℝ => t + Real.pi) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b - Real.pi)] with t h
    linarith
  have hshift (t : ℝ) : f (t + Real.pi) = -f t := by
    simp only [f, Complex.ofReal_add, add_mul, Complex.exp_add, mo76888_exp_shift d hd,
      mul_neg, mul_one]
  have hneg : Tendsto (fun t => -f t) atTop (𝓝 w) := by
    simpa only [Function.comp_def, hshift] using hf.comp ht
  have hself : w = -w := tendsto_nhds_unique hneg hf.neg
  have hz : w = 0 := by
    linear_combination (1 / 2 : ℂ) * hself
  have hnorm (t : ℝ) : ‖f t‖ = 1 := by
    simp [f, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 ‖w‖) := by
    simpa only [hnorm] using hf.norm
  have hwone : ‖w‖ = (1 : ℝ) := tendsto_nhds_unique hone tendsto_const_nhds
  simp [hz] at hwone

theorem OMA.solution : type_of% @OMA.S_mo_76888.main := by
  constructor
  · exact ⟨1, 0, mo76888_no_limit⟩
  · intro E _ _ U l _
    let F : ℝ → (E × E → ℂ) := fun t p => inner ℂ p.1 (U t p.2)
    let K : Set (E × E → ℂ) :=
      {f | ∀ p : E × E, f p ∈ Metric.closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖)}
    have hK : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
    have hF (t : ℝ) : F t ∈ K := by
      intro p
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [F, LinearIsometryEquiv.norm_map] using
        norm_inner_le_norm (𝕜 := ℂ) p.1 (U t p.2)
    have hle : map F l ≤ Filter.principal K := by
      rw [Filter.le_principal_iff]
      change ∀ᶠ t in l, F t ∈ K
      exact Filter.Eventually.of_forall hF
    obtain ⟨w, _, hw⟩ := hK.exists_clusterPt hle
    exact ⟨w, hw⟩
