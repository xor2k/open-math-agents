import OMAStatements.S_mo_319587

open scoped ENNReal
open OMA.S_mo_319587

private theorem ballOscillation_le_iff {f : ℕ → C(ℝ, ℝ)} {x r : ℝ} {a : ℝ≥0∞} :
    ballOscillation f x r ≤ a ↔
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, ∀ n, edist (f n y) (f n z) ≤ a := by
  simp only [ballOscillation, iSup_le_iff, Subtype.forall]
  exact ⟨fun h y hy z hz n => h n y hy z hz, fun h n y hy z hz => h y hy z hz n⟩

private theorem localOscillation_le_ballOscillation {f : ℕ → C(ℝ, ℝ)} {x r : ℝ}
    (hr : 0 < r) : localOscillation f x ≤ ballOscillation f x r :=
  iInf_le (fun s : {s : ℝ // 0 < s} => ballOscillation f x s) ⟨r, hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_319587.main := by
  intro f
  constructor
  · intro x a ha
    obtain ⟨r, hr⟩ := iInf_lt_iff.mp ha
    have hhalf : 0 < (r : ℝ) / 2 := half_pos r.property
    filter_upwards [Metric.ball_mem_nhds x hhalf] with y hy
    -- A ball of half the radius around a nearby center lies inside the original ball.
    have hsub : Metric.ball y ((r : ℝ) / 2) ⊆ Metric.ball x r :=
      Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hy])
    calc
      localOscillation f y ≤ ballOscillation f y ((r : ℝ) / 2) :=
        localOscillation_le_ballOscillation hhalf
      _ ≤ ballOscillation f x r := ballOscillation_le_iff.mpr fun u hu v hv n =>
        ballOscillation_le_iff.mp le_rfl u (hsub hu) v (hsub hv) n
      _ < a := hr
  · intro x
    rw [equicontinuousAt_iff_pair]
    constructor
    · intro hx U hU
      obtain ⟨ε, hε, hεU⟩ := mem_uniformity_edist.mp hU
      have hlt : localOscillation f x < ε := by simpa only [hx] using hε
      obtain ⟨r, hr⟩ := iInf_lt_iff.mp hlt
      refine ⟨Metric.ball x r, Metric.ball_mem_nhds x r.property, fun y hy z hz n => ?_⟩
      exact hεU ((ballOscillation_le_iff.mp le_rfl y hy z hz n).trans_lt hr)
    · intro h
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) bot_le
      obtain ⟨V, hV, hpair⟩ := h _ (edist_mem_uniformity hε)
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
      exact (localOscillation_le_ballOscillation hr).trans <|
        ballOscillation_le_iff.mpr fun y hy z hz n => le_of_lt (hpair y (hrV hy) z (hrV hz) n)
