import OMAStatements.S_arxiv_2311_01144

open OMA.S_arxiv_2311_01144

private lemma sum_powerset_insert_split {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (f : Finset α → ℕ) :
    (∑ t ∈ (insert a s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + (∑ t ∈ s.powerset, f (insert a t)) := by
  have hnot (t : Finset α) (ht : t ∈ s.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht him
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
    exact hnot _ ht (Finset.mem_insert_self _ _)
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image]
  intro t ht u hu he
  simpa [Finset.erase_insert, hnot t ht, hnot u hu] using
    congrArg (fun v : Finset α => v.erase a) he

private lemma sum_powerset_zeros_insert {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (f : ℕ → ℕ) :
    (∑ t ∈ (insert a s).powerset, f ((insert a s).card - t.card)) =
      ∑ t ∈ s.powerset, (f (s.card - t.card + 1) + f (s.card - t.card)) := by
  rw [sum_powerset_insert_split a s ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hsub := Finset.mem_powerset.mp ht
  have hcard := Finset.card_le_card hsub
  have hnot : a ∉ t := fun h => ha (hsub h)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hnot]
  have h₁ : s.card + 1 - t.card = s.card - t.card + 1 := by omega
  have h₂ : s.card + 1 - (t.card + 1) = s.card - t.card := by omega
  rw [h₁, h₂]

private lemma twice_sum_powerset_zeros {α : Type*} [DecidableEq α]
    (s : Finset α) :
    2 * (∑ t ∈ s.powerset, (s.card - t.card)) = s.card * 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_zeros_insert a s ha (fun k => k)]
    calc
      _ = 2 * (∑ t ∈ s.powerset, (2 * (s.card - t.card) + 1)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        omega
      _ = 2 * (2 * (∑ t ∈ s.powerset, (s.card - t.card)) + 2 ^ s.card) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.card_powerset]
      _ = _ := by
        rw [ih, Finset.card_insert_of_notMem ha, pow_succ]
        ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01144.main := by
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let s := (Finset.univ : Finset (Fin n)).erase a
  have ha : a ∉ s := by simp [s]
  have hu : insert a s = (Finset.univ : Finset (Fin n)) := by simp [s]
  have hc : s.card = n - 1 := by
    have h : (insert a s).card = n := by simp [hu]
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  have hp : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 2) * 2 := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  calc
    _ = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (n - t.card) / 2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t ht hnot
      have h : ¬ t.card ≤ n - 2 := fun h => hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
      omega
    _ = ∑ t ∈ (insert a s).powerset, ((insert a s).card - t.card) / 2 := by
      simp [hu]
    _ = ∑ t ∈ s.powerset, (s.card - t.card) := by
      rw [sum_powerset_zeros_insert a s ha (fun k => k / 2)]
      apply Finset.sum_congr rfl
      intro t ht
      omega
    _ = _ := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      calc
        _ = (n - 1) * (2 ^ (n - 2) * 2) := by
          simpa only [hc, hp] using twice_sum_powerset_zeros s
        _ = _ := by ring
