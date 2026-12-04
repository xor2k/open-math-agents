import OMAStatements.S_mo_128756
open OMA.S_mo_128756

theorem OMA.solution : type_of% @OMA.S_mo_128756.main := by
  intro M _ _ _ _ _ hcont
  classical
  let S : Set (Set M) :=
    {s | s.Nonempty ∧ IsClosed s ∧ ∀ ⦃x y : M⦄, x ∈ s → y ∈ s → x * y ∈ s}
  have huniv : Set.univ ∈ S := by
    refine ⟨Set.univ_nonempty, isClosed_univ, ?_⟩
    intro x y _ _
    exact Set.mem_univ _
  have hlower : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcs hchain hc
    let : Nonempty c := ⟨⟨hc.choose, hc.choose_spec⟩⟩
    let t : c → Set M := fun i => i.val
    have ht (i : c) : t i ∈ S := hcs i.property
    have hdir : Directed (· ⊇ ·) t := by
      intro i j
      by_cases hij : i.val = j.val
      · exact ⟨i, le_rfl, hij.le⟩
      · rcases hchain i.property j.property hij with h | h
        · exact ⟨i, le_rfl, h⟩
        · exact ⟨j, h, le_rfl⟩
    have hne : (⋂ i, t i).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir
        (fun i => (ht i).1) (fun i => (ht i).2.1.isCompact) (fun i => (ht i).2.1)
    refine ⟨⋂ i, t i, ⟨hne, isClosed_iInter (fun i => (ht i).2.1), ?_⟩, ?_⟩
    · intro x y hx hy
      exact Set.mem_iInter.mpr fun i =>
        (ht i).2.2 (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)
    · intro s hs x hx
      exact Set.mem_iInter.mp hx (⟨s, hs⟩ : c)
  obtain ⟨A, _, hA⟩ := zorn_superset_nonempty S hlower Set.univ huniv
  obtain ⟨a, ha⟩ := hA.1.1
  let B : Set M := (fun x => x * a) '' A
  have hBA : B ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hA.1.2.2 hx ha
  have hB : B ∈ S := by
    refine ⟨hA.1.1.image _, (hA.1.2.1.isCompact.image (hcont a)).isClosed, ?_⟩
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * (a * y), hA.1.2.2 hx (hA.1.2.2 ha hy), by simp only [mul_assoc]⟩
  have haB : a ∈ B := hA.2 hB hBA ha
  let C : Set M := {x | x ∈ A ∧ x * a = a}
  have hC : C ∈ S := by
    refine ⟨?_, hA.1.2.1.inter (isClosed_eq (hcont a) continuous_const), ?_⟩
    · obtain ⟨x, hx, heq⟩ := haB
      exact ⟨x, hx, heq⟩
    · intro x y hx hy
      refine ⟨hA.1.2.2 hx.1 hy.1, ?_⟩
      calc
        (x * y) * a = x * (y * a) := mul_assoc x y a
        _ = a := by rw [hy.2, hx.2]
  have hCA : C ⊆ A := fun _ hx => hx.1
  exact ⟨a, (hA.2 hC hCA ha).2⟩
