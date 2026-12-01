import OMAStatements.S_arxiv_2502_02989

open Asymptotics Filter Set OMA.S_arxiv_2502_02989
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ h
  set a : ℝ := (n : ℝ) - d
  have hr_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have hscale : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hr_pos.mono fun r hr => mul_pos hz hr⟩
    simpa only [id_eq, mul_zero] using
      (continuousWithinAt_id.const_mul z :
        ContinuousWithinAt (fun r : ℝ => z * r) (Ioi 0) 0).tendsto
  have hscaled :
      Tendsto (fun r : ℝ => sausageVolume Ω (z * r) / (z * r) ^ a) (𝓝[>] 0) (𝓝 M) :=
    h.comp hscale
  have hdiff : Tendsto
      (fun r : ℝ => z ^ a * (sausageVolume Ω (z * r) / (z * r) ^ a -
        sausageVolume Ω r / r ^ a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hscaled.sub h).const_mul (z ^ a)
  refine isLittleO_of_tendsto' (hr_pos.mono fun r hr hzero =>
    ((Real.rpow_pos_of_pos hr a).ne' hzero).elim) (hdiff.congr' ?_)
  filter_upwards [hr_pos] with r hr
  simp only [sub_div, Real.mul_rpow hz.le hr.le, mul_sub, ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hz a).ne']
