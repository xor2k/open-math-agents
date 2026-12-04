import OMAStatements.S_mo_130149

open OMA.S_mo_130149

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y hY hne q r hr hclear
  let p : SeminormFamily ℝ X Unit := fun _ => q
  letI : TopologicalSpace X := p.moduleFilterBasis.topology
  have hp : WithSeminorms p := ⟨rfl⟩
  letI : IsTopologicalAddGroup X := by
    first
    | exact hp.isTopologicalAddGroup
    | exact hp.topologicalAddGroup
  letI : ContinuousSMul ℝ X := hp.continuousSMul
  have hq : Continuous (q : X → ℝ) := hp.continuous_seminorm ()
  have hOpen : IsOpen (q.ball 0 r) := by
    rw [q.ball_zero_eq]
    exact isOpen_lt hq (continuous_const : Continuous (fun _ : X => r))
  have hDisjoint : Disjoint (q.ball 0 r) Y := by
    refine Set.disjoint_left.2 ?_
    intro y hyBall hyY
    exact (not_lt_of_ge (hclear y hyY)) ((q.mem_ball_zero).1 hyBall)
  obtain ⟨g, a, hBall, hgY⟩ :=
    geometric_hahn_banach_open (q.convex_ball 0 r) hOpen hY hDisjoint
  have ha : 0 < a := by
    simpa only [map_zero] using hBall 0 (q.mem_ball_self hr)
  have hpos (y : X) (hy : y ∈ Y) : 0 < g.toLinearMap y :=
    ha.trans_le (hgY y hy)
  refine ⟨g.toLinearMap, ?_, fun y hy => (hpos y hy).le⟩
  intro hg
  obtain ⟨y, hy⟩ := hne
  have hgy : g.toLinearMap y = 0 := by
    simp only [hg, LinearMap.zero_apply]
  exact (ne_of_gt (hpos y hy)) hgy
