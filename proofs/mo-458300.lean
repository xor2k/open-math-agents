import OMAStatements.S_mo_458300

open OMA.S_mo_458300

theorem OMA.solution : type_of% @OMA.S_mo_458300.main := by
  intro A _ V G H T _ _ _ _ _ _ κ ι Gv Hv Tv _ _ _ _ _ _ κv ιv locG locH locT
    _hκ_inj hι_surj hexact hexactv hcommκ hcommι
  dsimp only
  have hSel_eq : (⨅ v, (LinearMap.range (κv v)).comap (locH v)) =
      (⨅ v, LinearMap.ker (locT v)).comap ι := by
    ext h
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_ker]
    refine forall_congr' fun v => ?_
    have h1 : locT v (ι h) = ιv v (locH v h) := LinearMap.congr_fun (hcommι v) h
    rw [h1]
    exact (hexactv v (locH v h)).symm
  refine ⟨hSel_eq, ?_, ?_, ?_, ?_⟩
  · intro g
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range]
    intro v
    exact ⟨locG v g, (LinearMap.congr_fun (hcommκ v) g).symm⟩
  · intro s hs
    rw [hSel_eq, Submodule.mem_comap] at hs
    exact hs
  · intro t ht
    obtain ⟨s, hs⟩ := hι_surj t
    refine ⟨s, ?_, hs⟩
    rw [hSel_eq, Submodule.mem_comap, hs]
    exact ht
  · intro s _hs
    exact hexact s
