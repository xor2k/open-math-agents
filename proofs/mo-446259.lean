import OMAStatements.S_mo_446259

open OMA.S_mo_446259

private def chainLength {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun u => before p u v)).attach.sup (fun u =>
    have _h : u.val < v := (Finset.mem_filter.mp u.property).2.1
    chainLength p u.val)
termination_by v.val

private theorem chainLength_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    chainLength p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (chainLength p) := by
  rw [chainLength, Finset.sup_attach]

private theorem before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))}
    {a b c : Fin n} (hab : before p a b) (hbc : before p b c) : before p a c :=
  ⟨hab.1.trans hbc.1, fun q hq => (hab.2 q hq).trans (hbc.2 q hq)⟩

/-- A maximizing predecessor supplies a chain that can be extended by the current vertex. -/
private theorem chainLength_attained {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    ∃ t : List (Fin n), (v :: t).Pairwise (fun a b => before p b a) ∧
      (v :: t).length = chainLength p v := by
  refine (measure (fun a : Fin n => a.val)).wf.induction
    (C := fun a => ∃ t : List (Fin n), (a :: t).Pairwise (fun b c => before p c b) ∧
      (a :: t).length = chainLength p a) v ?_
  intro v ih
  rw [chainLength_eq]
  by_cases h : (Finset.univ.filter (fun u => before p u v)).Nonempty
  · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ h (chainLength p)
    have huv := (Finset.mem_filter.mp hu).2
    obtain ⟨t, ht, htlen⟩ := ih u huv.1
    refine ⟨u :: t, List.pairwise_cons.mpr ⟨?_, ht⟩, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact huv
      · exact before_trans ((List.pairwise_cons.mp ht).1 a ha) huv
    · rw [List.length_cons, htlen, hsup, Nat.add_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨[], by simp, by simp⟩

private theorem length_le_chainLength {n : ℕ} (p : Finset (Equiv.Perm (Fin n)))
    (v : Fin n) (t : List (Fin n)) (ht : (v :: t).Pairwise (fun a b => before p b a)) :
    (v :: t).length ≤ chainLength p v := by
  induction t generalizing v with
  | nil =>
    rw [chainLength_eq]
    exact Nat.le_add_right 1 _
  | cons u t ih =>
    obtain ⟨hvu, hut⟩ := List.pairwise_cons.mp ht
    have hu : u ∈ Finset.univ.filter (fun a => before p a v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu u (List.mem_cons_self ..)⟩
    have hle := (ih u hut).trans (Finset.le_sup (f := chainLength p) hu)
    rw [chainLength_eq, List.length_cons, Nat.add_comm]
    exact Nat.add_le_add_left hle 1

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨chainLength p, chainLength_eq p, ?_⟩
  have hbound (t : List (Fin n)) (ht : t.Pairwise (fun a b => before p b a)) :
      t.length ≤ Finset.univ.sup (chainLength p) := by
    cases t with
    | nil => exact Nat.zero_le _
    | cons v t =>
      exact (length_le_chainLength p v t ht).trans (Finset.le_sup (Finset.mem_univ v))
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v, _, hsup⟩ := Finset.exists_mem_eq_sup _ h (chainLength p)
    obtain ⟨t, ht, hlen⟩ := chainLength_attained p v
    refine ⟨v :: t, ht, hlen.trans hsup.symm, ?_⟩
    intro s hs
    simpa [hlen, hsup] using hbound s hs
  · have hsup : Finset.univ.sup (chainLength p) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
      rfl
    refine ⟨[], List.Pairwise.nil, hsup.symm, ?_⟩
    intro t ht
    simpa [hsup] using hbound t ht
