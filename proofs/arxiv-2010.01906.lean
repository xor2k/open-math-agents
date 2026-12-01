import OMAStatements.S_arxiv_2010_01906

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hcomm hnil
  have centralizer_iff_unit (B : L) (F : Module.End K M) (T : Module.End K W)
      (hB : ∀ x : L, e ⁅B, x⁆ = (F (e x).1, T (e x).2)) :
      OMA.S_arxiv_2010_01906.centralizerInLevi e B ↔ IsUnit T := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
    constructor
    · intro h w hw
      have hw' : T w = 0 := LinearMap.mem_ker.mp hw
      have hbr : ⁅B, e.symm (0, w)⁆ = 0 := by
        apply e.injective
        simpa only [e.apply_symm_apply, Prod.fst, Prod.snd, map_zero, hw', Prod.mk_zero_zero] using
          hB (e.symm (0, w))
      simpa using h (e.symm (0, w)) hbr
    · intro h x hx
      apply h
      rw [LinearMap.mem_ker]
      simpa [hx] using (congrArg Prod.snd (hB x)).symm
  refine ⟨centralizer_iff_unit A D (S + N) hA, ?_, (centralizer_iff_unit Ass Dss S hAss).symm⟩
  constructor
  · intro h
    have hcomm' : Commute (-N) (S + N) := (hcomm.add_right (Commute.refl N)).neg_left
    simpa using hnil.neg.isUnit_add_left_of_commute h hcomm'
  · intro h
    exact hnil.isUnit_add_left_of_commute h hcomm
