import OMAStatements.S_mo_169091
import Mathlib

open scoped Pointwise Topology in
theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hinj hCc hcone hint
  rw [← closure_subset_iff_isClosed]
  intro y hy
  let S : Set (V × WeakDual ℝ X) := {p | p.2 ∈ C}
  let f : V × WeakDual ℝ X → WeakDual ℝ X := fun p => p.2 + T p.1
  have hfc : Continuous f := continuous_snd.add (T.continuous.comp continuous_fst)
  have hne : (Filter.comap f (nhds y) ⊓ Filter.principal S).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    rw [mem_closure_iff_nhds] at hy
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 hU
    obtain ⟨z, hzt, c, hc, _, ⟨v, rfl⟩, rfl⟩ := hy t ht
    exact ⟨(v, c), hsub (by simpa [f, add_comm] using hzt), hc⟩
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (Filter.comap f (nhds y) ⊓ Filter.principal S)
  have hf𝒰 : Filter.Tendsto f 𝒰 (nhds y) := by
    have := h𝒰.trans inf_le_left
    exact Filter.tendsto_iff_comap.2 this
  have hS𝒰 : S ∈ 𝒰 := h𝒰 (Filter.mem_inf_of_right (Filter.mem_principal_self S))
  by_cases hb : ∃ R : ℝ, {p : V × WeakDual ℝ X | ‖p.1‖ ≤ R} ∈ 𝒰
  · obtain ⟨R, hR⟩ := hb
    have hcomp : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall _ _
    obtain ⟨v₀, hv₀, hlim⟩ := hcomp.ultrafilter_le_nhds (𝒰.map Prod.fst) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [hR] with p hp using by simpa using hp)
    have h1 : Filter.Tendsto (fun p : V × WeakDual ℝ X => p.2) 𝒰 (nhds (y - T v₀)) := by
      have h2 : Filter.Tendsto (fun p : V × WeakDual ℝ X => f p - T p.1) 𝒰 (nhds (y - T v₀)) :=
        hf𝒰.sub ((T.continuous.tendsto v₀).comp hlim)
      simpa [f] using h2
    have hmem : y - T v₀ ∈ C := hCc.mem_of_tendsto h1 (by filter_upwards [hS𝒰] with p hp using hp)
    exact ⟨y - T v₀, hmem, T v₀, ⟨v₀, rfl⟩, by simp⟩
  · push Not at hb
    exfalso
    have hbig : ∀ R : ℝ, {p : V × WeakDual ℝ X | R < ‖p.1‖} ∈ 𝒰 := by
      intro R
      have := hb R
      rw [← Ultrafilter.compl_mem_iff_notMem] at this
      filter_upwards [this] with p hp using by simpa using hp
    have hnorm : Filter.Tendsto (fun p : V × WeakDual ℝ X => ‖p.1‖) 𝒰 Filter.atTop :=
      Filter.tendsto_atTop.2 fun R => by filter_upwards [hbig R] with p hp using hp.le
    have hs : Filter.Tendsto (fun p : V × WeakDual ℝ X => ‖p.1‖⁻¹) 𝒰 (nhds 0) :=
      tendsto_inv_atTop_zero.comp hnorm
    have hsph : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
    obtain ⟨u, hu, hlim⟩ := hsph.ultrafilter_le_nhds (𝒰.map fun p => ‖p.1‖⁻¹ • p.1) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [hbig 0] with p hp
      simp only [Set.mem_preimage, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hp.ne')
    have h3 : Filter.Tendsto (fun p : V × WeakDual ℝ X => ‖p.1‖⁻¹ • f p) 𝒰 (nhds ((0 : ℝ) • y)) :=
      hs.smul hf𝒰
    have h4 : Filter.Tendsto (fun p : V × WeakDual ℝ X => ‖p.1‖⁻¹ • p.2) 𝒰 (nhds (-(T u))) := by
      have h5 : Filter.Tendsto (fun p : V × WeakDual ℝ X => ‖p.1‖⁻¹ • f p - T (‖p.1‖⁻¹ • p.1)) 𝒰
          (nhds ((0 : ℝ) • y - T u)) := h3.sub ((T.continuous.tendsto u).comp hlim)
      simp only [zero_smul, zero_sub] at h5
      refine h5.congr fun p => ?_
      simp [f, smul_add]
    have hmemC : -(T u) ∈ C := by
      refine hCc.mem_of_tendsto h4 ?_
      filter_upwards [hS𝒰, hbig 0] with p hp hp0
      exact hcone _ (inv_pos.2 (lt_of_le_of_lt le_rfl hp0)) _ hp
    have := hint _ hmemC ⟨-u, by simp⟩
    have h0 : T (-u) = T 0 := by simpa using this
    have := hinj h0
    simp at this
    subst this
    simp at hu
