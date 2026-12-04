import OMAStatements.S_mo_372870

open OMA.S_mo_372870
open Set Filter InnerProductSpace
open scoped Topology

lemma mo372870_vertical {k : ℕ} (p : ℂ → ℂ) (u : ℂ → Fin k → ℝ)
    (z : ℂ) (i : Fin k) :
    GraphMap p u z (Fin.natAdd 2 i) = u (p z) i := by
  simp

theorem OMA.solution : type_of% @OMA.S_mo_372870.main := by
  intro k Ω U u _ hConnected _ hMinimal hU hNonempty hSub hEq
  let V : Set ℂ := interior {x | u x = 0}
  have hV : IsOpen V := isOpen_interior
  have hzero : ∀ ⦃x⦄, x ∈ V → u x = 0 := by
    intro x hx
    exact (interior_subset : V ⊆ {z : ℂ | u z = 0}) hx
  have hUV : U ⊆ V := interior_maximal hEq hU
  have hchart (p : OpenPartialHomeomorph ℂ ℂ) (hp : IsPreconnected p.source)
      (hh : ∀ i, ∀ z ∈ p.source, HarmonicAt (fun w => GraphMap p u w i) z)
      (y : ℂ) (hy : y ∈ p.target) (hyV : y ∈ V) : p.target ⊆ V := by
    have hys : p.symm y ∈ p.source := p.map_target hy
    have hnear : ∀ᶠ w in 𝓝 (p.symm y), p w ∈ V := by
      apply (p.continuousAt hys).preimage_mem_nhds
      rw [p.right_inv hy]
      exact hV.mem_nhds hyV
    have hvanish : ∀ z ∈ p.source, u (p z) = 0 := by
      intro z hz
      funext i
      let F : ℂ → ℝ := fun w => GraphMap p u w (Fin.natAdd 2 i)
      have hF : AnalyticOnNhd ℝ F p.source :=
        fun w hw => HarmonicAt.analyticAt (hh (Fin.natAdd 2 i) w hw)
      have hF0 : F =ᶠ[𝓝 (p.symm y)] (0 : ℂ → ℝ) := by
        filter_upwards [hnear] with w hw
        change GraphMap p u w (Fin.natAdd 2 i) = 0
        rw [mo372870_vertical, hzero hw]
        rfl
      have hConst : AnalyticOnNhd ℝ (0 : ℂ → ℝ) p.source := analyticOnNhd_const
      have hIdentity := hF.eqOn_of_preconnected_of_eventuallyEq hConst hp hys hF0 hz
      change GraphMap p u z (Fin.natAdd 2 i) = 0 at hIdentity
      exact (mo372870_vertical p u z i).symm.trans hIdentity
    apply interior_maximal _ p.open_target
    intro x hx
    change u x = 0
    simpa only [p.right_inv hx] using hvanish (p.symm x) (p.map_target hx)
  have hcover : Ω ⊆ V ∪ interior Vᶜ := by
    intro x hx
    obtain ⟨p, hxT, _, hp, _, hh⟩ := hMinimal x hx
    by_cases h : ∃ y ∈ p.target, y ∈ V
    · obtain ⟨y, hyT, hyV⟩ := h
      exact Or.inl (hchart p hp hh y hyT hyV hxT)
    · apply Or.inr
      have hTV : p.target ⊆ Vᶜ := by
        intro y hyT hyV
        exact h ⟨y, hyT, hyV⟩
      exact interior_maximal hTV p.open_target hxT
  have hDisjoint : Disjoint V (interior Vᶜ) := by
    exact Set.disjoint_left.mpr fun x hx hy => (interior_subset hy) hx
  obtain ⟨y, hy⟩ := hNonempty
  have hMeet : (Ω ∩ V).Nonempty := ⟨y, hSub hy, hUV hy⟩
  have hAll : Ω ⊆ V :=
    IsPreconnected.subset_left_of_subset_union hV isOpen_interior hDisjoint
      hcover hMeet hConnected.isPreconnected
  intro x hx
  exact hzero (hAll hx)
