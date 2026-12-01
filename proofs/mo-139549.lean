import OMAStatements.S_mo_139549

open OMA.S_mo_139549

private theorem plan_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) : ∃ vs, Plan G s vs := by
  classical
  by_cases h : ∃ v, Frontier G s v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨vs, hvs⟩ := plan_exists G (insert v s)
    exact ⟨v :: vs, hv, hvs⟩
  · exact ⟨[], fun v hv => h ⟨v, hv⟩⟩
termination_by Fintype.card V - s.card
decreasing_by
  rw [Finset.card_insert_of_notMem hv.1]
  have := (insert v s).card_le_univ
  rw [Finset.card_insert_of_notMem hv.1] at this
  omega

private theorem exhausted_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : Finset V} (hs : s.Nonempty)
    (h : ∀ v, ¬ Frontier G s v) : s = Finset.univ := by
  classical
  have closed {u v : V} (hu : u ∈ s) (huv : G.Adj u v) : v ∈ s := by
    by_contra hv
    exact h v ⟨hv, u, hu, huv⟩
  obtain ⟨start, hstart⟩ := hs
  refine Finset.eq_univ_of_forall fun v => ?_
  have path := (G.reachable_iff_reflTransGen start v).mp (hG start v)
  induction path with
  | refl => exact hstart
  | tail _ huv ih => exact closed ih huv

private theorem plan_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {s : Finset V} (hs : s.Nonempty)
    {vs : List V} (h : Plan G s vs) : vs.length + s.card = Fintype.card V := by
  induction vs generalizing s with
  | nil =>
      rw [exhausted_eq_univ hG hs h]
      simp
  | cons v vs ih =>
      change Frontier G s v ∧ Plan G (insert v s) vs at h
      have hlen := ih (Finset.insert_nonempty v s) h.2
      rw [Finset.card_insert_of_notMem h.1.1] at hlen
      simp only [List.length_cons]
      omega

private theorem law_sums {α : Type*} (vs : List α) :
    ((law vs).map Prod.fst).sum = 1 ∧
    ((law vs).map (fun x => x.1 * (x.2 : ℚ))).sum = (vs.length : ℚ) + 1 := by
  induction vs with
  | nil => norm_num [law]
  | cons v vs ih =>
      obtain ⟨mass, mean⟩ := ih
      have half_mass : ((law vs).map (fun x => x.1 / 2)).sum = 1 / 2 := by
        simp only [div_eq_mul_inv, List.sum_map_mul_right, mass, one_mul]
      constructor
      · simp only [law, List.map_cons, List.map_map, List.sum_cons]
        change (1 : ℚ) / 2 + ((law vs).map (fun x => x.1 / 2)).sum = 1
        norm_num [half_mass]
      · have shift (x : ℚ × ℕ) :
            x.1 / 2 * ((1 + 2 * x.2 : ℕ) : ℚ) = x.1 / 2 + x.1 * (x.2 : ℚ) := by
          push_cast
          ring
        simp only [law, List.map_cons, List.map_map, List.sum_cons, List.length_cons]
        change (1 : ℚ) / 2 * (↑(1 : ℕ) : ℚ) +
          ((law vs).map (fun x => x.1 / 2 * ((1 + 2 * x.2 : ℕ) : ℚ))).sum =
          (↑(vs.length + 1) : ℚ) + 1
        simp only [shift, List.sum_map_add, half_mass, mean]
        simp only [Nat.cast_add, Nat.cast_one, mul_one]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V instF instD G hG start
  refine ⟨plan_exists G {start}, fun vs hvs => ⟨(law_sums vs).1, ?_⟩⟩
  rw [(law_sums vs).2]
  exact_mod_cast (show vs.length + 1 = Fintype.card V by
    simpa using plan_length hG (Finset.singleton_nonempty start) hvs)
