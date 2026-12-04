import OMAStatements.S_mo_301839
open OMA.S_mo_301839
open Filter Set
open scoped Topology

private lemma axis_limit_zero
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ U)
    {g : ℂ × ℂ → ℂ} (hg : ContinuousOn g U)
    (f : ℂ → ℂ × ℂ) (hf : Continuous f) (hf0 : f 0 = 0)
    (hz : ∀ z : ℂ, f z ∈ U → z ≠ 0 → g (f z) = 0) :
    g 0 = 0 := by
  have hUn : U ∈ 𝓝 (0 : ℂ × ℂ) := hU.mem_nhds h0
  have hf' : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ × ℂ)) := by
    simpa only [hf0] using
      (hf.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := by
    exact self_mem_nhdsWithin
  have he : (fun z => g (f z)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [hf'.eventually hUn, hne] with z hzU hzn
    exact hz z hzU hzn
  have hlim : Tendsto (fun z => g (f z)) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
    (hg.continuousAt hUn).tendsto.comp hf'
  have hlim0 : Tendsto (fun z => g (f z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique hlim hlim0

theorem OMA.solution : type_of% @OMA.S_mo_301839.main := by
  rintro ⟨U, a, b, hU, h0, ha, hb, hab, h⟩
  have ha0 : a 0 = 0 := by
    refine axis_limit_zero hU h0 ha (fun z => (0, z))
      (continuous_const.prodMk continuous_id) rfl ?_
    intro z hz hn
    have hp : (0, z) ≠ (0 : ℂ × ℂ) := by
      intro he
      exact hn (congrArg Prod.snd he)
    have hm : a (0, z) * z = 0 := by
      simpa using h (0, z) hz hp
    exact (mul_eq_zero.mp hm).resolve_right hn
  have hb0 : b 0 = 0 := by
    refine axis_limit_zero hU h0 hb (fun z => (z, 0))
      (continuous_id.prodMk continuous_const) rfl ?_
    intro z hz hn
    have hp : (z, 0) ≠ (0 : ℂ × ℂ) := by
      intro he
      exact hn (congrArg Prod.fst he)
    have hm : b (z, 0) * z = 0 := by
      simpa using (h (z, 0) hz hp).symm
    exact (mul_eq_zero.mp hm).resolve_right hn
  exact hab.elim (fun hna => hna ha0) (fun hnb => hnb hb0)
