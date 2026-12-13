import OMAStatements.S_mo_110633

theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  have hopen {X : Type} [TopologicalSpace X] {u v : X → ℝ}
      (hu : LowerSemicontinuous u) (hv : UpperSemicontinuous v) :
      IsOpen {x | v x < u x} := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨a, hva, hau⟩ := exists_between (show v x < u x from hx)
    filter_upwards [hv x a hva, hu x a hau] with y hy hy'
    exact lt_trans hy hy'
  refine ⟨?_, ?_, ?_⟩
  · intro X _ u v hu hv
    exact ⟨hopen hu hv, fun x hx => max_eq_left (le_of_lt hx)⟩
  · intro X _ u v uk hk hv hle
    refine ⟨fun k => hopen (hk k).lowerSemicontinuous hv, ?_⟩
    intro x hx
    exact Set.mem_iInter.mpr fun k => lt_of_lt_of_le hx (hle k x)
  · refine ⟨Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)), fun _ => 0,
      isClosed_singleton.upperSemicontinuous_indicator zero_le_one,
      continuous_const.upperSemicontinuous, ?_⟩
    have heq : {x : ℝ | 0 < Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)) x} =
        {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [Set.indicator, hx]
    rw [heq]
    exact not_isOpen_singleton 0
