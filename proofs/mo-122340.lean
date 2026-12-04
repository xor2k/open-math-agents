import OMAStatements.S_mo_122340
open OMA.S_mo_122340

lemma oma_mo122340_partitionTest_iff {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset (Finset V)) :
    partitionTest s ↔ ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s := by
  constructor
  · rintro ⟨hempty, hcard⟩
    have hsingle (v : V) : ∃ c, s.filter (fun d => v ∈ d) = {c} :=
      Finset.card_eq_one.mp (hcard v)
    have hindep : s.SupIndep id := by
      apply Finset.supIndep_iff_pairwiseDisjoint.mpr
      intro c hc d hd hne
      change Disjoint c d
      apply Finset.disjoint_left.mpr
      intro v hvc hvd
      obtain ⟨e, he⟩ := hsingle v
      have hcf : c ∈ s.filter (fun t => v ∈ t) := Finset.mem_filter.mpr ⟨hc, hvc⟩
      have hdf : d ∈ s.filter (fun t => v ∈ t) := Finset.mem_filter.mpr ⟨hd, hvd⟩
      rw [he, Finset.mem_singleton] at hcf hdf
      exact hne (hcf.trans hdf.symm)
    have hsup : s.sup id = (Finset.univ : Finset V) := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨c, hc⟩ := hsingle v
      have hcf : c ∈ s.filter (fun t => v ∈ t) := by rw [hc, Finset.mem_singleton]
      obtain ⟨hcs, hvc⟩ := Finset.mem_filter.mp hcf
      exact Finset.mem_sup.mpr ⟨c, hcs, hvc⟩
    exact ⟨⟨s, hindep, hsup, hempty⟩, rfl⟩
  · rintro ⟨P, rfl⟩
    refine ⟨P.bot_notMem, ?_⟩
    intro v
    obtain ⟨c, hc, hvc⟩ := P.exists_mem (Finset.mem_univ v)
    apply Finset.card_eq_one.mpr
    refine ⟨c, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hvd⟩
      by_contra hne
      have hdc : Disjoint d c := P.disjoint hd hc hne
      exact Finset.disjoint_left.mp hdc hvd hvc
    · rintro rfl
      exact ⟨hc, hvc⟩

theorem OMA.solution : type_of% @OMA.S_mo_122340.main := by
  intro V _ _ G _
  have hmem (s : Finset (Finset V)) :
      s ∈ search G ↔
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.parts = s ∧ acceptable G P.parts := by
    rw [search, Finset.mem_filter]
    constructor
    · rintro ⟨_, ht, ha⟩
      obtain ⟨P, hP⟩ := (oma_mo122340_partitionTest_iff s).mp ht
      exact ⟨P, hP, hP.symm ▸ ha⟩
    · rintro ⟨P, rfl, ha⟩
      refine ⟨?_, (oma_mo122340_partitionTest_iff P.parts).mpr ⟨P, rfl⟩, ha⟩
      apply Finset.mem_powerset.mpr
      intro c _
      exact Finset.mem_powerset.mpr (Finset.subset_univ c)
  refine ⟨hmem, ?_⟩
  constructor
  · rintro he ⟨P, ha⟩
    have hm := (hmem P.parts).mpr ⟨P, rfl, ha⟩
    simpa [he] using hm
  · intro hn
    ext s
    constructor
    · intro hm
      obtain ⟨P, _, ha⟩ := (hmem s).mp hm
      exact (hn ⟨P, ha⟩).elim
    · simp
