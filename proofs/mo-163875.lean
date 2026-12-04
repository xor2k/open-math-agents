import OMAStatements.S_mo_163875
open OMA.S_mo_163875
open Set

lemma oma_closed_sUnion {X : Type} [TopologicalSpace X] {D : Set (Set X)}
    (hf : D.Finite) (hc : ∀ C ∈ D, IsClosed C) : IsClosed (⋃₀ D) := by
  induction D, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert C D hC hD ih =>
      rw [Set.sUnion_insert]
      exact (hc C (mem_insert C D)).union (ih (fun E hE => hc E (mem_insert_of_mem C hE)))

lemma oma_open_filter_fip {X : Type} [TopologicalSpace X] {F : Set (Set X)}
    (hF : IsOpenFilter F) {D : Set (Set X)} (hDF : D ⊆ F) (hD : D.Finite) :
    (⋂₀ D).Nonempty := by
  have hU : (univ : Set X) ∈ F := by
    obtain ⟨U, hU⟩ := hF.2.1
    exact hF.2.2.2.2 U hU univ isOpen_univ (subset_univ U)
  have hI : ⋂₀ D ∈ F := by
    induction D, hD using Set.Finite.induction_on with
    | empty => simpa using hU
    | @insert U D hU hD ih =>
        rw [Set.sInter_insert]
        exact hF.2.2.2.1 U (hDF (mem_insert U D)) (⋂₀ D)
          (ih (fun V hV => hDF (mem_insert_of_mem U hV)))
  by_contra hn
  have he : ⋂₀ D = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  exact hF.2.2.1 (he ▸ hI)

lemma oma_extend_open_filter {X : Type} [TopologicalSpace X] {F : Set (Set X)}
    (hF : IsOpenFilter F) : ∃ G, IsOpenUltrafilter G ∧ F ⊆ G := by
  let P : Set (Set (Set X)) := {G | IsOpenFilter G}
  have hub : ∀ c ⊆ P, IsChain (fun A B => A ⊆ B) c → c.Nonempty →
      ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hs U hU => mem_sUnion.mpr ⟨s, hs, hU⟩⟩
    change IsOpenFilter (⋃₀ c)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨A, hA, hUA⟩ := mem_sUnion.mp hU
      exact (hc hA : IsOpenFilter A).1 U hUA
    · obtain ⟨A, hA⟩ := hne
      obtain ⟨U, hUA⟩ := (hc hA : IsOpenFilter A).2.1
      exact ⟨U, mem_sUnion.mpr ⟨A, hA, hUA⟩⟩
    · intro h
      obtain ⟨A, hA, he⟩ := mem_sUnion.mp h
      exact (hc hA : IsOpenFilter A).2.2.1 he
    · intro U hU V hV
      obtain ⟨A, hA, hUA⟩ := mem_sUnion.mp hU
      obtain ⟨B, hB, hVB⟩ := mem_sUnion.mp hV
      rcases hchain.total hA hB with hab | hba
      · exact mem_sUnion.mpr ⟨B, hB, (hc hB : IsOpenFilter B).2.2.2.1 U (hab hUA) V hVB⟩
      · exact mem_sUnion.mpr ⟨A, hA, (hc hA : IsOpenFilter A).2.2.2.1 U hUA V (hba hVB)⟩
    · intro U hU V hV hUV
      obtain ⟨A, hA, hUA⟩ := mem_sUnion.mp hU
      exact mem_sUnion.mpr ⟨A, hA, (hc hA : IsOpenFilter A).2.2.2.2 U hUA V hV hUV⟩
  obtain ⟨G, hFG, hm⟩ := zorn_subset_nonempty P hub F hF
  refine ⟨G, ⟨hm.1, ?_⟩, hFG⟩
  intro H hH hGH
  exact Subset.antisymm (hm.2 hH hGH) hGH

lemma oma_filter_of_no_finite_dense {X : Type} [TopologicalSpace X]
    (h : ¬ ∃ S : Set X, S.Finite ∧ Dense S) :
    ∃ F : Set (Set X), IsOpenFilter F ∧ ¬ (⋂₀ F).Nonempty := by
  let F : Set (Set X) :=
    {U | IsOpen U ∧ ∃ S : Set X, S.Finite ∧ (closure S)ᶜ ⊆ U}
  refine ⟨F, ⟨fun U hU => hU.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨univ, isOpen_univ, ∅, finite_empty, subset_univ _⟩
  · intro he
    obtain ⟨_, S, hS, hsub⟩ := he
    have hc : univ ⊆ closure S := by
      intro x _
      by_contra hx
      exact hsub (show x ∈ (closure S)ᶜ from hx)
    exact h ⟨S, hS, dense_iff_closure_eq.mpr (Subset.antisymm (subset_univ _) hc)⟩
  · intro U hU V hV
    obtain ⟨hoU, S, hS, hs⟩ := hU
    obtain ⟨hoV, T, hT, ht⟩ := hV
    refine ⟨hoU.inter hoV, S ∪ T, hS.union hT, ?_⟩
    intro x hx
    refine ⟨hs ?_, ht ?_⟩
    · exact fun hxs => hx (closure_mono (subset_union_left : S ⊆ S ∪ T) hxs)
    · exact fun hxt => hx (closure_mono (subset_union_right : T ⊆ S ∪ T) hxt)
  · intro U hU V hoV hUV
    obtain ⟨_, S, hS, hs⟩ := hU
    exact ⟨hoV, S, hS, hs.trans hUV⟩
  · rintro ⟨x, hx⟩
    have hmem : (closure ({x} : Set X))ᶜ ∈ F :=
      ⟨isClosed_closure.isOpen_compl, {x}, finite_singleton x, Subset.rfl⟩
    exact (mem_sInter.mp hx _ hmem) (subset_closure (mem_singleton x))

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_163875.main := by
  classical
  intro X _
  tfae_have 1 → 2 := by
    intro h C ho hf
    by_contra hn
    let D : Set (Set X) := (fun U : Set X => Uᶜ) '' C
    have hc : ∀ V ∈ D, IsClosed V := by
      rintro V ⟨U, hU, rfl⟩
      exact (ho U hU).isClosed_compl
    have hu : ⋃₀ D = univ := by
      apply Subset.antisymm (subset_univ _)
      intro x _
      by_contra hx
      apply hn
      refine ⟨x, mem_sInter.mpr ?_⟩
      intro U hU
      by_contra hxu
      exact hx (mem_sUnion.mpr ⟨Uᶜ, ⟨U, hU, rfl⟩, hxu⟩)
    obtain ⟨E, hED, he, hec⟩ := h D hc hu
    let A : Set (Set X) := (fun U : Set X => Uᶜ) '' E
    have ha : A ⊆ C := by
      rintro U ⟨V, hV, rfl⟩
      obtain ⟨W, hW, rfl⟩ := hED hV
      simpa using hW
    obtain ⟨x, hx⟩ := hf A ha (he.image _)
    have hxe : x ∈ ⋃₀ E := by rw [hec]; exact mem_univ x
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hxe
    exact (mem_sInter.mp hx Vᶜ ⟨V, hV, rfl⟩) hxV
  tfae_have 2 → 3 := by
    intro h F hF
    exact h F hF.1 (fun _ hDF hD => oma_open_filter_fip hF hDF hD)
  tfae_have 3 → 4 := by
    intro h F hF
    exact h F hF.1
  tfae_have 4 → 5 := by
    intro h
    by_contra hn
    obtain ⟨F, hF, hempty⟩ := oma_filter_of_no_finite_dense hn
    obtain ⟨G, hG, hFG⟩ := oma_extend_open_filter hF
    obtain ⟨x, hx⟩ := h G hG
    exact hempty ⟨x, mem_sInter.mpr (fun U hU => mem_sInter.mp hx U (hFG hU))⟩
  tfae_have 5 → 1 := by
    rintro ⟨S, hS, hd⟩ C hc hu
    have hex : ∀ x : X, ∃ U ∈ C, x ∈ U := by
      intro x
      apply mem_sUnion.mp
      rw [hu]
      exact mem_univ x
    choose f hf hxf using hex
    refine ⟨f '' S, ?_, hS.image f, ?_⟩
    · rintro U ⟨x, hx, rfl⟩
      exact hf x
    · have hclosed : IsClosed (⋃₀ (f '' S)) :=
        oma_closed_sUnion (hS.image f) (by
          rintro U ⟨x, hx, rfl⟩
          exact hc _ (hf x))
      have hs : S ⊆ ⋃₀ (f '' S) :=
        fun x hx => mem_sUnion.mpr ⟨f x, ⟨x, hx, rfl⟩, hxf x⟩
      have hh := closure_minimal hs hclosed
      rw [hd.closure_eq] at hh
      exact Subset.antisymm (subset_univ _) hh
  tfae_finish
