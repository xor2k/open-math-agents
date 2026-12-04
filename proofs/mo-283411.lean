import OMAStatements.S_mo_283411

open OMA.S_mo_283411

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  classical
  intro C Q _ step edge region start hforward hbackward hterminates
  let : Fintype Q := Fintype.ofFinite Q
  let bounded (q : Q) : Prop := ∃ k : ℕ, ∀ n, HasTrace edge q n → n ≤ k
  have bounded_of_successors (q : Q) (h : ∀ r, edge q r → bounded r) : bounded q := by
    let bound (r : Q) : ℕ := if hr : edge q r then (h r hr).choose else 0
    refine ⟨Finset.univ.sup bound + 1, ?_⟩
    intro n hn
    cases hn with
    | zero => exact Nat.zero_le _
    | @next c d n hcd hd =>
      have h₁ : n ≤ bound d := by
        simpa [bound, hcd] using (h d hcd).choose_spec n hd
      have h₂ : bound d ≤ Finset.univ.sup bound :=
        Finset.le_sup (f := bound) (Finset.mem_univ d)
      exact Nat.succ_le_succ (h₁.trans h₂)
  have next_unbounded (c : {c : C // ¬ bounded (region c)}) :
      ∃ d : {c : C // ¬ bounded (region c)}, step c.1 d.1 := by
    have hex : ∃ q, edge (region c.1) q ∧ ¬ bounded q := by
      by_contra hn
      apply c.2
      apply bounded_of_successors
      intro q he
      by_contra hq
      exact hn ⟨q, he, hq⟩
    obtain ⟨q, he, hq⟩ := hex
    obtain ⟨d, hcd, hd⟩ := hbackward c.1 q he
    exact ⟨⟨d, by simpa [hd] using hq⟩, hcd⟩
  have hbounded : bounded (region start) := by
    by_contra hs
    let f : ℕ → {c : C // ¬ bounded (region c)} :=
      Nat.rec ⟨start, hs⟩ (fun _ c => (next_unbounded c).choose)
    apply hterminates
    refine ⟨fun n => (f n).1, rfl, ?_⟩
    intro n
    exact (next_unbounded (f n)).choose_spec
  have project {c : C} {n : ℕ} (h : HasTrace step c n) :
      HasTrace edge (region c) n := by
    induction h with
    | zero c => exact HasTrace.zero _
    | next hcd hd ih => exact HasTrace.next (hforward _ _ hcd) ih
  obtain ⟨k, hk⟩ := hbounded
  let lengths := (Finset.range (k + 1)).filter (HasTrace step start)
  have hmem {n : ℕ} (hn : HasTrace step start n) : n ∈ lengths := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hk n (project hn))), hn⟩
  have hnonempty : lengths.Nonempty := ⟨0, hmem (HasTrace.zero start)⟩
  refine ⟨lengths.max' hnonempty, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem lengths hnonempty)).2
  · intro m hm
    exact Finset.le_max' lengths m (hmem hm)
