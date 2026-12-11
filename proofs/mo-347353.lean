import OMAStatements.S_mo_347353

open OMA.S_mo_347353

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I _ A g jets hcont hana hchange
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
      continuousOn_coordChange := by
        intro i j
        exact ((A.continuousOn_jacobian i j).pow n).smul continuousOn_const
      coordChange_comp := by
        intro i j k x hx v
        change A.jacobian j k x ^ n * (A.jacobian i j x ^ n * v) =
          A.jacobian i k x ^ n * v
        rw [← mul_assoc, ← mul_pow, A.jacobian_comp i j k x hx] }
  let s : ∀ x, L.Fiber x := fun x => wronskian jets (A.chartAt x) x
  have hlocal (i : I) (x : X) (hx : x ∈ A.domain i) :
      (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x := by
    change A.jacobian (A.chartAt x) i x ^ n * wronskian jets (A.chartAt x) x =
      wronskian jets i x
    exact (hchange (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  refine ⟨L, s, rfl, ?_, ?_, hlocal, ?_, ?_, ?_⟩
  · intro i j x v
    rfl
  · apply continuous_iff_continuousAt.mpr
    intro x
    rw [FiberBundle.continuousAt_section]
    change ContinuousAt (fun y => (L.localTriv (A.chartAt x) ⟨y, s y⟩).2) x
    have hopen : IsOpen (A.domain (A.chartAt x)) := (A.chart _).open_source
    have hx : x ∈ A.domain (A.chartAt x) := A.mem_chartAt x
    apply ((hcont (A.chartAt x)).continuousAt (hopen.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hlocal _ y hy
  · intro i
    apply AnalyticOnNhd.congr (A.chart i).open_target (hana i)
    intro z hz
    exact (hlocal i _ ((A.chart i).map_target hz)).symm
  · intro i j
    change AnalyticOnNhd ℂ (fun z => A.jacobian i j ((A.chart i).symm z) ^ n * 1)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' A.domain j)
    simp only [mul_one]
    exact (A.analytic_jacobian i j).pow n
  · intro C i x hC
    simp only [wronskian, Matrix.det_mul, mul_eq_zero, hC, false_or, true_and]
