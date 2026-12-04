import OMAStatements.S_mo_351421

open OMA.S_mo_351421

lemma mo351421_filter_split {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred fun x => ¬ p x] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  by_cases h : p x <;> simp [h]

lemma mo351421_card_compl_image {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset (Finset α)) : (s.image fun t => tᶜ).card = s.card := by
  apply Finset.card_image_of_injOn
  intro u _ v _ h
  simpa only [compl_compl] using congrArg (fun t : Finset α => tᶜ) h

lemma mo351421_card_small (n : ℕ) :
    (Finset.univ.filter fun s : Finset (Fin n) => s.card < 2).card = n + 1 := by
  classical
  let A := (Finset.univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n))
  have he : (Finset.univ.filter fun s : Finset (Fin n) => s.card < 2) =
      insert ∅ A := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, A,
      Finset.mem_image]
    constructor
    · intro h
      by_cases h0 : s.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
        exact Or.inr ⟨x, hx.symm⟩
    · rintro (rfl | ⟨x, rfl⟩) <;> simp
  have h_empty : (∅ : Finset (Fin n)) ∉ A := by simp [A]
  have hA : A.card = n := by
    dsimp [A]
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y h
      simpa using h
  rw [he, Finset.card_insert_of_notMem h_empty, hA]

theorem OMA.solution : type_of% @OMA.S_mo_351421.main := by
  intro n hn
  classical
  let a : Fin n := ⟨0, by omega⟩
  let U : Finset (Finset (Fin n)) := Finset.univ
  let G := U.filter fun s => 2 ≤ s.card ∧ 2 ≤ sᶜ.card
  let L := U.filter fun s => s.card < 2
  let R := U.filter fun s => sᶜ.card < 2
  let P := G.filter fun s => a ∈ s
  let Q := G.filter fun s => a ∉ s
  let f : Finset (Fin n) → Finset (Finset (Fin n)) := fun s => {s, sᶜ}
  have hcard (s : Finset (Fin n)) : s.card + sᶜ.card = n := by
    simpa using Finset.card_add_card_compl s
  have hR : L.image (fun s => sᶜ) = R := by
    ext s
    simp only [L, R, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hs
      exact ⟨sᶜ, hs, compl_compl s⟩
  have hLR : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    have hl := (Finset.mem_filter.mp hs).2
    have hr := (Finset.mem_filter.mp ht).2
    have hc := hcard s
    omega
  have hbad : (U.filter fun s => ¬ (2 ≤ s.card ∧ 2 ≤ sᶜ.card)) = L ∪ R := by
    ext s
    simp [L, R, U] <;> omega
  have hsum : G.card + (L.card + R.card) = U.card := by
    have h := mo351421_filter_split U (fun s => 2 ≤ s.card ∧ 2 ≤ sᶜ.card)
    change G.card + (U.filter fun s => ¬ (2 ≤ s.card ∧ 2 ≤ sᶜ.card)).card =
      U.card at h
    rwa [hbad, Finset.card_union_of_disjoint hLR] at h
  have hLcard : L.card = n + 1 := mo351421_card_small n
  have hRcard : R.card = L.card := by
    rw [← hR]
    exact mo351421_card_compl_image L
  have hQ : P.image (fun s => sᶜ) = Q := by
    ext s
    simp only [P, Q, G, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨⟨ht, htc⟩, ha⟩, rfl⟩
      simp [ht, htc, ha]
    · rintro ⟨⟨hs, hsc⟩, ha⟩
      refine ⟨sᶜ, ?_, compl_compl s⟩
      simp [hs, hsc, ha]
  have hPcard : P.card + P.card = G.card := by
    have h := mo351421_filter_split G (fun s => a ∈ s)
    change P.card + Q.card = G.card at h
    rwa [← hQ, mo351421_card_compl_image] at h
  have hI : I n = P.image f := by
    change G.image f = P.image f
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases ha : a ∈ s
      · exact ⟨s, Finset.mem_filter.mpr ⟨hs, ha⟩, rfl⟩
      · have hg := (Finset.mem_filter.mp hs).2
        have hsc : sᶜ ∈ G := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg.symm⟩
        refine ⟨sᶜ, Finset.mem_filter.mpr ⟨hsc, by simpa using ha⟩, ?_⟩
        simp [f, Finset.pair_comm]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (Finset.mem_filter.mp hs).1, rfl⟩
  have hIcard : (I n).card = P.card := by
    rw [hI]
    apply Finset.card_image_of_injOn
    intro s hs t ht he
    have hm : s ∈ f t := by
      rw [← he]
      simp [f]
    have hor : s = t ∨ s = tᶜ := by simpa [f] using hm
    rcases hor with h | h
    · exact h
    · have hsa := (Finset.mem_filter.mp (show s ∈ P from hs)).2
      have hta := (Finset.mem_filter.mp (show t ∈ P from ht)).2
      rw [h] at hsa
      exact False.elim ((Finset.mem_compl.mp hsa) hta)
  have hUcard : U.card = 2 ^ n := by
    simp [U, Fintype.card_finset]
  have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  omega
