import OMAStatements.S_mo_482126

open OMA.S_mo_482126

namespace Mo482126

inductive Point where
  | origin
  | cell (level : ℕ) (column : Set ℕ)

open Point

def tail (N : ℕ) (C : Set (Set ℕ)) : Set Point :=
  fun
  | origin => True
  | cell k c => N ≤ k ∧ c ∉ C

lemma origin_mem_tail (N : ℕ) (C : Set (Set ℕ)) : origin ∈ tail N C :=
  True.intro

lemma cell_mem_tail {N k : ℕ} {C : Set (Set ℕ)} {c : Set ℕ} :
    cell k c ∈ tail N C ↔ N ≤ k ∧ c ∉ C :=
  Iff.rfl

instance pointTopology : TopologicalSpace Point where
  IsOpen s :=
    origin ∈ s → ∃ N : ℕ, ∃ C : Set (Set ℕ), C.Finite ∧ tail N C ⊆ s
  isOpen_univ := by
    intro _
    exact ⟨0, ∅, Set.finite_empty, Set.subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht hx
    obtain ⟨N, C, hC, hCs⟩ := hs hx.1
    obtain ⟨M, D, hD, hDt⟩ := ht hx.2
    refine ⟨max N M, C ∪ D, hC.union hD, ?_⟩
    intro x hx'
    cases x with
    | origin => exact hx
    | cell k c =>
      obtain ⟨hk, hc⟩ := cell_mem_tail.mp hx'
      have hs' : cell k c ∈ tail N C :=
        cell_mem_tail.mpr ⟨(le_max_left N M).trans hk, fun h => hc (Or.inl h)⟩
      have ht' : cell k c ∈ tail M D :=
        cell_mem_tail.mpr ⟨(le_max_right N M).trans hk, fun h => hc (Or.inr h)⟩
      exact ⟨hCs hs', hDt ht'⟩
  isOpen_sUnion := by
    intro S hS hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨N, C, hC, hsub⟩ := hS s hs hxs
    exact ⟨N, C, hC, fun _ hy => Set.mem_sUnion.mpr ⟨s, hs, hsub hy⟩⟩

lemma point_isOpen_iff {s : Set Point} :
    IsOpen s ↔ (origin ∈ s → ∃ N : ℕ, ∃ C : Set (Set ℕ), C.Finite ∧ tail N C ⊆ s) :=
  Iff.rfl

lemma tail_open (N : ℕ) {C : Set (Set ℕ)} (hC : C.Finite) :
    IsOpen (tail N C) :=
  point_isOpen_iff.mpr fun _ => ⟨N, C, hC, fun _ h => h⟩

lemma cell_singleton_open (k : ℕ) (c : Set ℕ) :
    IsOpen ({cell k c} : Set Point) := by
  apply point_isOpen_iff.mpr
  intro h
  have he : origin = cell k c := Set.mem_singleton_iff.mp h
  cases he

lemma origin_nhds_iff {s : Set Point} :
    s ∈ nhds origin ↔ ∃ N : ℕ, ∃ C : Set (Set ℕ), C.Finite ∧ tail N C ⊆ s := by
  constructor
  · intro hs
    obtain ⟨t, hts, ht, hx⟩ := mem_nhds_iff.mp hs
    obtain ⟨N, C, hC, hsub⟩ := point_isOpen_iff.mp ht hx
    exact ⟨N, C, hC, hsub.trans hts⟩
  · rintro ⟨N, C, hC, hsub⟩
    exact mem_nhds_iff.mpr ⟨tail N C, hsub, tail_open N hC, origin_mem_tail N C⟩

def column : Point → Set ℕ
  | origin => ∅
  | cell _ c => c

lemma isWSpace : IsWSpace Point := by
  classical
  intro x
  cases x with
  | origin =>
    refine ⟨fun n h => tail n (Set.range fun i : Fin n => column (h i)), ?_, ?_⟩
    · intro n h
      exact (tail_open n (Set.finite_range fun i : Fin n => column (h i))).mem_nhds
        (origin_mem_tail _ _)
    · intro p hp
      have hmove (n k : ℕ) (c : Set ℕ) (he : p n = cell k c) :
          n ≤ k ∧ c ∉ Set.range (fun i : Fin n => column (p i.val)) := by
        have hstep : p n ∈ tail n (Set.range fun i : Fin n => column (p i.val)) := hp n
        rw [he] at hstep
        exact cell_mem_tail.mp hstep
      have hcolumn (c : Set ℕ) :
          ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, p n ≠ cell k c := by
        by_cases h : ∃ m k : ℕ, p m = cell k c
        · obtain ⟨m, k, hmk⟩ := h
          apply Filter.eventually_atTop.mpr
          refine ⟨m + 1, ?_⟩
          intro n hmn j hnj
          have hprev : c ∈ Set.range (fun i : Fin n => column (p i.val)) :=
            ⟨⟨m, Nat.lt_of_succ_le hmn⟩, congrArg column hmk⟩
          exact (hmove n j c hnj).2 hprev
        · exact Filter.Eventually.of_forall fun n k hnk => h ⟨n, k, hnk⟩
      apply Filter.tendsto_iff_forall_eventually_mem.mpr
      intro s hs
      obtain ⟨N, C, hC, hsub⟩ := origin_nhds_iff.mp hs
      have hskip : ∀ᶠ n : ℕ in Filter.atTop, ∀ c ∈ C, ∀ k : ℕ, p n ≠ cell k c :=
        (Filter.eventually_all_finite hC).mpr fun c _ => hcolumn c
      filter_upwards [Filter.eventually_ge_atTop N, hskip] with n hn hnC
      apply hsub
      generalize hpn : p n = y
      cases y with
      | origin => exact origin_mem_tail N C
      | cell k c =>
        exact cell_mem_tail.mpr ⟨hn.trans (hmove n k c hpn).1, fun hc => hnC c hc k hpn⟩
  | cell k c =>
    have hsingleton : ({cell k c} : Set Point) ∈ nhds (cell k c) :=
      (cell_singleton_open k c).mem_nhds (Set.mem_singleton _)
    refine ⟨fun _ _ => {cell k c}, fun _ _ => hsingleton, ?_⟩
    intro p hp
    apply Filter.tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    apply Filter.Eventually.of_forall
    intro n
    have he : p n = cell k c := Set.mem_singleton_iff.mp (hp n)
    rw [he]
    exact mem_of_mem_nhds hs

lemma hasCountablePseudocharacter : HasCountablePseudocharacter Point := by
  intro x
  cases x with
  | origin =>
    refine ⟨fun n => tail n ∅, fun n => tail_open n Set.finite_empty, ?_⟩
    apply Set.Subset.antisymm
    · intro y hy
      cases y with
      | origin => exact Set.mem_singleton _
      | cell k c =>
        have ht : cell k c ∈ tail (k + 1) ∅ := Set.mem_iInter.mp hy (k + 1)
        exact False.elim (Nat.not_succ_le_self k (cell_mem_tail.mp ht).1)
    · intro y hy
      have he : y = origin := Set.mem_singleton_iff.mp hy
      subst y
      exact Set.mem_iInter.mpr fun n => origin_mem_tail n ∅
  | cell k c =>
    refine ⟨fun _ => {cell k c}, fun _ => cell_singleton_open k c, ?_⟩
    ext y
    simp

lemma not_firstCountable : ¬ FirstCountableTopology Point := by
  classical
  intro h
  letI : FirstCountableTopology Point := h
  obtain ⟨s, hs⟩ := Filter.exists_antitone_basis (nhds origin)
  have hb : ∀ k : ℕ, ∃ N : ℕ, ∃ C : Set (Set ℕ), C.Finite ∧ tail N C ⊆ s k :=
    fun k => origin_nhds_iff.mp (hs.mem k)
  choose N C hC hsub using hb
  have hcount : (⋃ k : ℕ, C k).Countable :=
    Set.countable_iUnion fun k => (hC k).countable
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hcount
  let c : Set ℕ := {i | i ∉ f i}
  have hout : c ∉ ⋃ k : ℕ, C k := by
    intro hc
    obtain ⟨i, hi⟩ := hf hc
    have hdiag : i ∈ c ↔ i ∉ c := by
      change (i ∉ f i) ↔ i ∉ c
      rw [hi]
    by_cases hmem : i ∈ c
    · exact (hdiag.mp hmem) hmem
    · exact hmem (hdiag.mpr hmem)
  have htarget : tail 0 {c} ∈ nhds origin :=
    (tail_open 0 (Set.finite_singleton c)).mem_nhds (origin_mem_tail 0 {c})
  obtain ⟨k, hk⟩ := hs.mem_iff.mp htarget
  have hpoint : cell (N k) c ∈ tail (N k) (C k) :=
    cell_mem_tail.mpr ⟨le_rfl, fun hc => hout (Set.mem_iUnion.mpr ⟨k, hc⟩)⟩
  have hbad : cell (N k) c ∈ tail 0 {c} := hk (hsub k hpoint)
  exact (cell_mem_tail.mp hbad).2 (Set.mem_singleton c)

end Mo482126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482126.main) := by
  intro h
  exact Mo482126.not_firstCountable
    (@h Mo482126.Point Mo482126.pointTopology
      Mo482126.isWSpace Mo482126.hasCountablePseudocharacter)
