import OMAStatements.S_mo_267701
open OMA.S_mo_267701
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_267701.main := by
  classical
  intro n X _ _ _ _ _ F x hx
  let z : X → TStar n X := fun y => ⟨y, 0⟩
  have hz : Continuous z := by
    exact (Bundle.contMDiff_zeroSection (n := 0) (IB := 𝓡 n) ℝ
      (fun y : X => TangentSpace (𝓡 n) y →L[ℝ] Bundle.Trivial X ℝ y)).continuous
  have hn : z ⁻¹' (microSupport n F)ᶜ ∈ 𝓝 x :=
    (isClosed_closure.isOpen_compl.preimage hz).mem_nhds hx
  filter_upwards [hn] with y hy
  by_contra h
  exact hy (subset_closure h)
