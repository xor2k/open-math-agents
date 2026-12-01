import OMAStatements.S_mo_347353

open OMA.S_mo_347353

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I _ A g jets hContinuous hAnalytic hOverlap
  let n := g * (g + 1) / 2
  let L : VectorBundleCore ℂ X ℂ I :=
    { baseSet := A.domain
      isOpen_baseSet := fun i => (A.chart i).open_source
      indexAt := A.chartAt
      mem_baseSet_at := A.mem_chartAt
      coordChange := fun i j x => A.jacobian i j x ^ n • ContinuousLinearMap.id ℂ ℂ
      coordChange_self := by
        intro i x hx v
        change A.jacobian i i x ^ n * v = v
        rw [A.jacobian_self i x hx, one_pow, one_mul]
      continuousOn_coordChange := fun i j =>
        ((A.continuousOn_jacobian i j).pow n).smul continuousOn_const
      coordChange_comp := by
        intro i j k x hx v
        change A.jacobian j k x ^ n * (A.jacobian i j x ^ n * v) =
          A.jacobian i k x ^ n * v
        rw [← mul_assoc, ← mul_pow, A.jacobian_comp i j k x hx] }
  let s (x : X) : L.Fiber x := wronskian jets (A.chartAt x) x
  have hCoord (i j : I) (x : X) (v : ℂ) :
      L.coordChange i j x v = A.jacobian i j x ^ n * v := rfl
  have hLocal (i : I) (x : X) (hx : x ∈ A.domain i) :
      (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x := by
    rw [VectorBundleCore.localTriv_apply]
    exact (hOverlap (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  refine ⟨L, s, rfl, hCoord, ?_, hLocal, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_section ℂ, L.trivializationAt, ← L.localTrivAt_def]
    have hMem : x ∈ A.domain (L.indexAt x) := A.mem_chartAt x
    have hNhd := (A.chart (L.indexAt x)).open_source.mem_nhds hMem
    exact ((hContinuous (L.indexAt x)).continuousAt hNhd).congr <|
      Filter.mem_of_superset hNhd fun y hy => (hLocal (L.indexAt x) y hy).symm
  · intro i
    exact (hAnalytic i).congr (A.chart i).open_target fun z hz =>
      (hLocal i ((A.chart i).symm z) ((A.chart i).symm.map_source hz)).symm
  · intro i j
    simp only [hCoord, mul_one]
    exact (A.analytic_jacobian i j).pow n
  · intro C i x hC
    simp [wronskian, Matrix.det_mul, mul_eq_zero, hC]
