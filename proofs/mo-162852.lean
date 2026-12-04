import OMAStatements.S_mo_162852

open OMA.S_mo_162852

inductive OMAOnlyDrops : State → State → Prop
  | refl (s : State) : OMAOnlyDrops s s
  | step {s t u : State} : Drop s t → OMAOnlyDrops t u → OMAOnlyDrops s u

lemma oma_falls_iff (s t : State) :
    t ∈ falls s.1 s.2.1 s.2.2 ↔ OMAOnlyDrops s t := by
  rcases s with ⟨h, l, r⟩
  change t ∈ falls h l r ↔ OMAOnlyDrops (h, l, r) t
  induction h generalizing l r with
  | nil =>
      simp only [falls, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact .refl _
      · intro hh
        cases hh with
        | refl => rfl
        | step hd _ => cases hd
  | cons a h ih =>
      simp only [falls, Finset.mem_insert, Finset.mem_union, ih]
      constructor
      · rintro (rfl | hl | hr)
        · exact .refl _
        · exact .step (.left a h l r) hl
        · exact .step (.right a h l r) hr
      · intro hh
        cases hh with
        | refl => exact Or.inl rfl
        | step hd hh =>
            cases hd with
            | left => exact Or.inr (Or.inl hh)
            | right => exact Or.inr (Or.inr hh)

lemma oma_lifts_iff (s t : State) : t ∈ lifts s ↔ Pick s t := by
  constructor
  · rcases s with ⟨h, l, r⟩
    simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hp : l.take (i + 1) ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hh
        omega
      have hh := Pick.left h (l.take (i + 1)) (l.drop (i + 1)) r hp
      rwa [List.take_append_drop] at hh
    · have hp : r.take (i + 1) ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hh
        omega
      have hh := Pick.right h l (r.take (i + 1)) (r.drop (i + 1)) hp
      rwa [List.take_append_drop] at hh
  · intro hh
    cases hh with
    | left h p q r hp =>
        have hp' : p.length ≠ 0 := by simpa using hp
        have ht : p.length - 1 + 1 = p.length := by omega
        simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        left
        refine ⟨p.length - 1, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        · rw [ht]
          simp
    | right h l p q hp =>
        have hp' : p.length ≠ 0 := by simpa using hp
        have ht : p.length - 1 + 1 = p.length := by omega
        simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        right
        refine ⟨p.length - 1, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        · rw [ht]
          simp

lemma oma_table_succ (s t : State) (k : ℕ) :
    t ∈ table s (k + 1) ↔
      OMAOnlyDrops s t ∨
        ∃ u v, OMAOnlyDrops s u ∧ Pick u v ∧ t ∈ table v k := by
  simp only [table, Finset.mem_union, Finset.mem_biUnion, oma_falls_iff, oma_lifts_iff]
  constructor
  · rintro (h | ⟨u, hu, v, hv, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, v, hu, hv, ht⟩
  · rintro (h | ⟨u, v, hu, hv, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, v, hv, ht⟩

lemma oma_run_prepend_drops {s t u : State} {k : ℕ} (h : OMAOnlyDrops s t) :
    Run t k u → Run s k u := by
  induction h with
  | refl => exact id
  | step hd _ ih =>
      intro hr
      exact .drop hd (ih hr)

lemma oma_table_prepend_drop {s t : State} (h : Drop s t) (u : State) (k : ℕ)
    (hu : u ∈ table t k) : u ∈ table s k := by
  cases k with
  | zero =>
      exact (oma_falls_iff s u).2 (.step h ((oma_falls_iff t u).1 hu))
  | succ k =>
      apply (oma_table_succ s u k).2
      rcases (oma_table_succ t u k).1 hu with hh | ⟨v, w, hv, hw, hu⟩
      · exact Or.inl (.step h hh)
      · exact Or.inr ⟨v, w, .step h hv, hw, hu⟩

lemma oma_run_mem_table {s t : State} {k : ℕ} (h : Run s k t) (b : ℕ)
    (hb : k ≤ b) : t ∈ table s b := by
  induction h generalizing b with
  | done s =>
      cases b with
      | zero => exact (oma_falls_iff s s).2 (.refl s)
      | succ b => exact (oma_table_succ s s b).2 (Or.inl (.refl s))
  | drop hd _ ih =>
      exact oma_table_prepend_drop hd _ b (ih b hb)
  | pick hp _ ih =>
      cases b with
      | zero => omega
      | succ b =>
          exact (oma_table_succ _ _ b).2 (Or.inr ⟨_, _, .refl _, hp, ih b (by omega)⟩)

lemma oma_table_has_run (s t : State) (b : ℕ) (h : t ∈ table s b) :
    ∃ k ≤ b, Run s k t := by
  induction b generalizing s with
  | zero =>
      exact ⟨0, le_rfl, oma_run_prepend_drops ((oma_falls_iff s t).1 h) (.done t)⟩
  | succ b ih =>
      rcases (oma_table_succ s t b).1 h with hd | ⟨u, v, hu, hv, ht⟩
      · exact ⟨0, Nat.zero_le _, oma_run_prepend_drops hd (.done t)⟩
      · obtain ⟨k, hk, hr⟩ := ih v ht
        exact ⟨k + 1, by omega, oma_run_prepend_drops hu (.pick hv hr)⟩

lemma oma_drop_prefix (p h l r : List ℕ) :
    OMAOnlyDrops (p ++ h, l, r) (h, p.reverse ++ l, r) := by
  induction p generalizing l with
  | nil => simpa using OMAOnlyDrops.refl (h, l, r)
  | cons a p ih =>
      apply OMAOnlyDrops.step (.left a (p ++ h) l r)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (a :: l)

lemma oma_transfer_left (p r : List ℕ) {u : State} {k : ℕ} :
    Run ([], [], p.reverse ++ r) k u →
      Run ([], p, r) (k + p.length) u := by
  induction p generalizing r with
  | nil => simpa
  | cons a p ih =>
      intro h
      have hh : Run ([], [], p.reverse ++ (a :: r)) k u := by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h
      have hp : Pick ([], a :: p, r) ([a], p, r) :=
        Pick.left [] [a] p r (by simp)
      have hd : Drop ([a], p, r) ([], p, a :: r) := .right a [] p r
      simpa only [List.length_cons, Nat.add_succ] using Run.pick hp (Run.drop hd (ih (a :: r) hh))

lemma oma_reverse_run (p : List ℕ) (a : ℕ) :
    Run (p ++ [a], [], []) (p.length + 1) ((p ++ [a]).reverse, [], []) := by
  have hp : p ++ [a] ≠ [] := by simp
  have hpick : Pick ([], [], p ++ [a]) ((p ++ [a]).reverse, [], []) := by
    simpa only [List.append_nil] using Pick.right [] [] (p ++ [a]) [] hp
  have hr : Run ([], [], p ++ [a]) 1 ((p ++ [a]).reverse, [], []) :=
    .pick hpick (.done _)
  have ht : Run ([], p.reverse, [a]) (p.length + 1) ((p ++ [a]).reverse, [], []) := by
    have hh : Run ([], [], p.reverse.reverse ++ [a]) 1 ((p ++ [a]).reverse, [], []) := by
      simpa only [List.reverse_reverse] using hr
    simpa [Nat.add_comm] using oma_transfer_left p.reverse [a] hh
  have hd : Drop ([a], p.reverse, []) ([], p.reverse, [a]) := .right a [] p.reverse []
  have hf : OMAOnlyDrops (p ++ [a], [], []) ([a], p.reverse, []) := by
    simpa only [List.append_nil] using oma_drop_prefix p [a] [] []
  exact oma_run_prepend_drops hf (.drop hd ht)

lemma oma_bounded_run (l : List ℕ) : Run (l, [], []) l.length (l.reverse, [], []) := by
  induction l using List.reverseRecOn with
  | nil => exact .done _
  | append_singleton p a ih => simpa using oma_reverse_run p a

lemma oma_sum_threshold (n m : ℕ) :
    (∑ k ∈ Finset.range n, if m ≤ k then 0 else 1) = min n m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      split <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_162852.main := by
  intro n
  classical
  let P : ℕ → Prop := fun k => Run (initial n) k (flipped n)
  have hn : P n := by
    simpa [P, initial, flipped] using oma_bounded_run (List.range n)
  have hex : ∃ k, P k := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  have hmin (k : ℕ) (hk : P k) : m ≤ k := Nat.find_min' hex hk
  have tab (k : ℕ) : flipped n ∈ table (initial n) k ↔ m ≤ k := by
    constructor
    · intro h
      obtain ⟨j, hjk, hj⟩ := oma_table_has_run _ _ _ h
      exact (hmin j hj).trans hjk
    · intro h
      exact oma_run_mem_table hm k h
  have ha : answer n = m := by
    simp only [answer, tab, oma_sum_threshold, min_eq_right (hmin n hn)]
  rw [ha]
  refine ⟨hm, ?_⟩
  intro k hk
  exact hmin k hk
