import OMAStatements.S_arxiv_2212_11995

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  have continuousEval : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have tendstoProjection (x : ℕ → W) (hx : Tendsto x atTop (𝓝 a)) :
      Tendsto (fun n => (P n).val.starProjection (x n)) atTop (𝓝 (Q.val.starProjection a)) :=
    (continuousEval.tendsto (Q.val.starProjection, a)).comp (hP.prodMk_nhds hx)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => (P n).val.starProjection_apply_mem a, ?_⟩
    simpa only [Q.val.starProjection_eq_self_iff.mpr ha] using
      tendstoProjection (fun _ => a) tendsto_const_nhds
  · rintro ⟨x, hx, hxlim⟩
    have hproj := tendstoProjection x hxlim
    have hfix : (fun n => (P n).val.starProjection (x n)) = x :=
      funext fun n => (P n).val.starProjection_eq_self_iff.mpr (hx n)
    rw [hfix] at hproj
    exact Q.val.starProjection_eq_self_iff.mp (tendsto_nhds_unique hproj hxlim)
