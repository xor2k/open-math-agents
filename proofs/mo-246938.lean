import OMAStatements.S_mo_246938

open OMA.S_mo_246938

private def mo246938p : Plane := (1, 0)
private def mo246938q : Plane := (0, 0)
private def mo246938r : Plane := (0, 1)
private def mo246938L := segment ℝ mo246938p mo246938q
private def mo246938R := segment ℝ mo246938q mo246938r

private lemma mo246938_fst {x : Plane} (hx : x ∈ mo246938R) : x.1 = 0 := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  simp [mo246938q, mo246938r]

private lemma mo246938_snd {x : Plane} (hx : x ∈ mo246938L) : x.2 = 0 := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  simp [mo246938p, mo246938q]

private lemma mo246938_pq : mo246938p ≠ mo246938q := by
  intro h
  have he := congrArg Prod.fst h
  norm_num [mo246938p, mo246938q] at he

private lemma mo246938_qr : mo246938q ≠ mo246938r := by
  intro h
  have he := congrArg Prod.snd h
  norm_num [mo246938q, mo246938r] at he

private lemma mo246938_pr : mo246938p ≠ mo246938r := by
  intro h
  have he := congrArg Prod.fst h
  norm_num [mo246938p, mo246938r] at he

private lemma mo246938_qL : mo246938q ∈ mo246938L :=
  right_mem_segment ℝ mo246938p mo246938q

private lemma mo246938_qR : mo246938q ∈ mo246938R :=
  left_mem_segment ℝ mo246938q mo246938r

private lemma mo246938_pL : mo246938p ∈ mo246938L :=
  left_mem_segment ℝ mo246938p mo246938q

private lemma mo246938_rR : mo246938r ∈ mo246938R :=
  right_mem_segment ℝ mo246938q mo246938r

private lemma mo246938_pR : mo246938p ∉ mo246938R := by
  intro h
  have he := mo246938_fst h
  norm_num [mo246938p] at he

private lemma mo246938_rL : mo246938r ∉ mo246938L := by
  intro h
  have he := mo246938_snd h
  norm_num [mo246938r] at he

private lemma mo246938_inter : mo246938L ∩ mo246938R = {mo246938q} := by
  ext x
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mpr (Prod.ext (mo246938_fst hx.2) (mo246938_snd hx.1))
  · rintro (rfl : x = mo246938q)
    exact ⟨mo246938_qL, mo246938_qR⟩

private lemma mo246938_no_cross {a b : Plane}
    (ha : a ∈ mo246938L) (ha' : a ∉ mo246938R)
    (hb : b ∈ mo246938R) (hb' : b ∉ mo246938L)
    (h : segment ℝ a b ⊆ mo246938L ∪ mo246938R) : False := by
  have hax : a.1 ≠ 0 := by
    intro he
    have eq : a = mo246938q := Prod.ext he (mo246938_snd ha)
    exact ha' (eq ▸ mo246938_qR)
  have hby : b.2 ≠ 0 := by
    intro he
    have eq : b = mo246938q := Prod.ext (mo246938_fst hb) he
    exact hb' (eq ▸ mo246938_qL)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases h hm with hmL | hmR
  · have hh := mo246938_snd hmL
    simp [mo246938_snd ha] at hh
    exact hby (by linarith)
  · have hh := mo246938_fst hmR
    simp [mo246938_fst hb] at hh
    exact hax (by linarith)

private lemma mo246938_sub {a b : Plane}
    (h : segment ℝ a b ⊆ mo246938L ∪ mo246938R) :
    segment ℝ a b ⊆ mo246938L ∨ segment ℝ a b ⊆ mo246938R := by
  have ha := h (left_mem_segment ℝ a b)
  have hb := h (right_mem_segment ℝ a b)
  by_cases haL : a ∈ mo246938L
  · by_cases hbL : b ∈ mo246938L
    · exact Or.inl ((convex_segment mo246938p mo246938q : Convex ℝ mo246938L).segment_subset haL hbL)
    · have hbR := hb.resolve_left hbL
      by_cases haR : a ∈ mo246938R
      · exact Or.inr ((convex_segment mo246938q mo246938r : Convex ℝ mo246938R).segment_subset haR hbR)
      · exact (mo246938_no_cross haL haR hbR hbL h).elim
  · have haR := ha.resolve_left haL
    by_cases hbR : b ∈ mo246938R
    · exact Or.inr ((convex_segment mo246938q mo246938r : Convex ℝ mo246938R).segment_subset haR hbR)
    · have hbL := hb.resolve_right hbR
      exact (mo246938_no_cross hbL hbR haR haL (by rwa [segment_symm])).elim

private lemma mo246938_union_facets :
    straightFacets (mo246938L ∪ mo246938R) = {mo246938L, mo246938R} := by
  ext e
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
    rcases mo246938_sub hsub with hL | hR
    · exact Set.mem_insert_iff.mpr (Or.inl (Set.Subset.antisymm hL
        (hmax _ _ mo246938_pq hL Set.subset_union_left)))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
        (Set.Subset.antisymm hR (hmax _ _ mo246938_qr hR Set.subset_union_right)))
  · intro he
    rcases Set.mem_insert_iff.mp he with h | h
    · subst e
      refine ⟨⟨_, _, mo246938_pq, rfl⟩, Set.subset_union_left, ?_⟩
      intro a b hab hcontain hsub
      exact (mo246938_sub hsub).resolve_right (fun hs => mo246938_pR (hs (hcontain mo246938_pL)))
    · have eq := Set.mem_singleton_iff.mp h
      subst e
      refine ⟨⟨_, _, mo246938_qr, rfl⟩, Set.subset_union_right, ?_⟩
      intro a b hab hcontain hsub
      exact (mo246938_sub hsub).resolve_left (fun hs => mo246938_rL (hs (hcontain mo246938_rR)))

private lemma mo246938_segment_facets (a b : Plane) (hab : a ≠ b) :
    straightFacets (segment ℝ a b) = {segment ℝ a b} := by
  ext e
  constructor
  · rintro ⟨he, hsub, hmax⟩
    exact Set.mem_singleton_iff.mpr (Set.Subset.antisymm hsub (hmax a b hab hsub (fun _ hx => hx)))
  · intro he
    rcases Set.mem_singleton_iff.mp he with rfl
    exact ⟨⟨a, b, hab, rfl⟩, fun _ hx => hx, fun _ _ _ _ hs => hs⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246938.main) := by
  intro h
  have hh := h mo246938p mo246938q mo246938r
    mo246938_pq mo246938_qr mo246938_pr mo246938_inter
  change (straightFacets (mo246938L ∪ mo246938R)).ncard + 2 ≤ _ at hh
  rw [mo246938_union_facets, convexHull_pair, mo246938_segment_facets _ _ mo246938_pr] at hh
  have hne : mo246938L ≠ mo246938R := by
    intro he
    exact mo246938_pR (he ▸ mo246938_pL)
  simp [Set.ncard_pair hne] at hh
