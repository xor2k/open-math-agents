import OMAStatements.S_mo_282109


namespace W282109



end W282109

theorem OMA.solution : type_of% @OMA.S_mo_282109.main := by
  intro n hn u inCone
  have hpair : ∀ (m : Fin n → ℝ) (i : Fin n), ∑ k, m k * u (Sum.inl i) k = m i := by
    intro m i
    simp [u, Pi.single_apply]
  have hF : ∀ m : Fin n → ℝ, ∑ k, m k * u (Sum.inr false) k = -∑ k, m k := by
    intro m
    simp [u]
  have hT : ∀ m : Fin n → ℝ, ∑ k, m k * u (Sum.inr true) k = ∑ k, m k := by
    intro m
    simp [u]
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    have key : ∀ (s : Bool), 0 ≤ (if s then x i else -x i) →
        ∃ σ : Fin n × Bool, ∃ c : Fin n ⊕ Bool → ℝ,
          (∀ ρ, 0 ≤ c ρ) ∧ (∀ ρ, ¬ inCone σ ρ → c ρ = 0) ∧ x = ∑ ρ, c ρ • u ρ := by
      intro s hs
      refine ⟨(i, s), Sum.elim (fun j => x j - x i)
        (fun t => if t = s then (if s then x i else -x i) else 0), ?_, ?_, ?_⟩
      · rintro (j | t)
        · simpa using hi j (Finset.mem_univ _)
        · simp only [Sum.elim_inr]
          split_ifs with h h' <;> simp_all
      · rintro (j | t) h
        · have : j = i := by
            by_contra hne; exact h hne
          simp [this]
        · have : t ≠ s := h
          simp [this]
      · funext k
        rw [Fintype.sum_sum_type]
        cases s <;> simp [u, Pi.single_apply]
    rcases le_total 0 (x i) with h | h
    · exact key true (by simpa using h)
    · exact key false (by simpa using h)
  · intro a b D
    have hsingle : ∀ (i : Fin n) (t : ℝ), ∑ k, (Pi.single i t : Fin n → ℝ) k = t := by
      intro i t; simp
    have other : ∀ i : Fin n, ∃ j : Fin n, j ≠ i := by
      intro i
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    constructor
    · intro h
      have i0 : Fin n := Classical.arbitrary _
      have vertex : ∀ (s : Bool), ∃ m : Fin n → ℝ, (∀ j, j ≠ i0 → m j = 0) ∧
          (∑ k, m k) = m i0 ∧
          (∑ k, m k * u (Sum.inr s) k = -D (Sum.inr s)) ∧
          -D (Sum.inl i0) < m i0 ∧
          -D (Sum.inr (!s)) < ∑ k, m k * u (Sum.inr (!s)) k := by
        intro s
        obtain ⟨m, h1, h2⟩ := h (i0, s)
        have hz : ∀ j, j ≠ i0 → m j = 0 := by
          intro j hj
          have := h1 (Sum.inl j) hj
          rw [hpair] at this
          simpa [D] using this
        refine ⟨m, hz, Fintype.sum_eq_single i0 hz, h1 (Sum.inr s) rfl, ?_, ?_⟩
        · have := h2 (Sum.inl i0) (fun h : i0 ≠ i0 => h rfl)
          rwa [hpair] at this
        · exact h2 (Sum.inr (!s)) (by cases s <;> simp [inCone])
      obtain ⟨m, _, hs, he, hp, ho⟩ := vertex true
      obtain ⟨m', _, hs', he', hp', ho'⟩ := vertex false
      simp only [Bool.not_true, Bool.not_false, hF, hT, hs, hs'] at he ho he' ho'
      simp [D] at he ho he' ho' hp hp'
      constructor <;> linarith
    · rintro ⟨hb, hab⟩ ⟨i, s⟩
      refine ⟨Pi.single i (if s then b else a), ?_, ?_⟩
      · rintro (j | t) h
        · have hj : j ≠ i := h
          rw [hpair]; simp [D, hj]
        · have ht : t = s := h
          subst ht
          cases t
          · rw [hF, hsingle]; simp [D]
          · rw [hT, hsingle]; simp [D]
      · rintro (j | t) h
        · have hj : j = i := by
            by_contra hne; exact h hne
          subst hj
          rw [hpair]
          cases s <;> simp [D] <;> linarith
        · have ht : t ≠ s := h
          cases t <;> cases s
          · exact absurd rfl ht
          · rw [hF, hsingle]; simp [D]; linarith
          · rw [hT, hsingle]; simp [D]; linarith
          · exact absurd rfl ht
