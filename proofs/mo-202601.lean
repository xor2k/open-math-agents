import OMAStatements.S_mo_202601

open OMA.S_mo_202601 (commGraph)

private theorem reachable_of_commute {G : Type} [Group G] {a b : {g : G // g ≠ 1}}
    (h : (a : G) * b = b * a) : (commGraph G).Reachable a b := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := commGraph G) ⟨hab, Or.inl h⟩

theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  constructor
  · intro G _ z hz hcenter
    apply (SimpleGraph.connected_iff_exists_forall_reachable (G := commGraph G)).2
    refine ⟨⟨z, hz⟩, fun x => reachable_of_commute ?_⟩
    exact (Subgroup.mem_center_iff.mp hcenter x.val).symm
  · intro H K _ _ _ _
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    obtain ⟨b, hb⟩ := exists_ne (1 : K)
    let left : {g : H × K // g ≠ 1} := ⟨(a, 1), fun h => ha (congrArg Prod.fst h)⟩
    let right (k : K) (hk : k ≠ 1) : {g : H × K // g ≠ 1} :=
      ⟨(1, k), fun h => hk (congrArg Prod.snd h)⟩
    have reachRight (k : K) (hk : k ≠ 1) :
        (commGraph (H × K)).Reachable left (right k hk) := by
      apply reachable_of_commute
      change (a, (1 : K)) * ((1 : H), k) = (1, k) * (a, 1)
      simp [Prod.mk_mul_mk]
    apply (SimpleGraph.connected_iff_exists_forall_reachable (G := commGraph (H × K))).2
    refine ⟨left, ?_⟩
    rintro ⟨⟨h, k⟩, hne⟩
    by_cases hk : k = 1
    · subst k
      refine (reachRight b hb).trans (reachable_of_commute ?_)
      change ((1 : H), b) * (h, 1) = (h, 1) * (1, b)
      simp [Prod.mk_mul_mk]
    · refine (reachRight k hk).trans (reachable_of_commute ?_)
      change ((1 : H), k) * (h, k) = (h, k) * (1, k)
      simp [Prod.mk_mul_mk]
