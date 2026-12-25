import OMAStatements.S_mo_441700

open OMA.S_mo_441700 Polynomial

private lemma dimMk_eq (k : ℕ) (hk : k % 2 = 0) :
    dimMk k = if k % 12 = 2 then k / 12 else k / 12 + 1 := by
  have hbij : ∀ (b0 m : ℕ), b0 < 2 →
      (∀ t < m, 6 * (2 * t + b0) ≤ k) →
      (∀ t < m, 4 * ((k - 6 * (2 * t + b0)) / 4) + 6 * (2 * t + b0) = k) →
      (∀ a b : ℕ, 4 * a + 6 * b = k → ∃ t < m, b = 2 * t + b0) →
      dimMk k = m := by
    intro b0 m hb0 hle hsol hinv
    unfold dimMk
    have hcard :
        (((Finset.range (k / 4 + 1)).product (Finset.range (k / 6 + 1))).filter
          (fun p => 4 * p.1 + 6 * p.2 = k)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun p _ => (p.2 - b0) / 2) ?_ ?_ ?_
      · intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        obtain ⟨t, ht, hb⟩ := hinv p.1 p.2 hmem
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        obtain ⟨t₁, _, hb₁⟩ := hinv p₁.1 p₁.2 h1
        obtain ⟨t₂, _, hb₂⟩ := hinv p₂.1 p₂.2 h2
        ext <;> omega
      · intro t ht
        have ht' : t < m := Finset.mem_range.mp ht
        let b := 2 * t + b0
        let a := (k - 6 * b) / 4
        have hb_le : 6 * b ≤ k := hle t ht'
        have hsum : 4 * a + 6 * b = k := hsol t ht'
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hsum⟩, by omega⟩
        exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    simpa using hcard
  have hr_cases : k % 12 = 0 ∨ k % 12 = 2 ∨ k % 12 = 4 ∨
                  k % 12 = 6 ∨ k % 12 = 8 ∨ k % 12 = 10 := by omega
  rcases hr_cases with h | h | h | h | h | h
  · rw [if_neg (by omega)]
    exact hbij 0 (k / 12 + 1) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨b / 2, by omega, by omega⟩)
  · rw [if_pos h]
    exact hbij 1 (k / 12) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨(b - 1) / 2, by omega, by omega⟩)
  · rw [if_neg (by omega)]
    exact hbij 0 (k / 12 + 1) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨b / 2, by omega, by omega⟩)
  · rw [if_neg (by omega)]
    exact hbij 1 (k / 12 + 1) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨(b - 1) / 2, by omega, by omega⟩)
  · rw [if_neg (by omega)]
    exact hbij 0 (k / 12 + 1) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨b / 2, by omega, by omega⟩)
  · rw [if_neg (by omega)]
    exact hbij 1 (k / 12 + 1) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun a b hab => ⟨(b - 1) / 2, by omega, by omega⟩)

theorem OMA.solution : type_of% @OMA.S_mo_441700.main := by
  refine ⟨?_, dimMk_eq, ?_, ?_, ?_, ?_⟩
  · refine ⟨C (27653197824000) * X ^ 9 + C (48063891456000) * X ^ 8 +
      C (46282005504000) * X ^ 7 + C (32665185792000) * X ^ 6 +
      C (17809569792000) * X ^ 5 + C (5279651414784) * X ^ 4 +
      C (1090744862976) * X ^ 3 + C (132289046208) * X ^ 2 +
      C (3957458688) * X + C (-18748800), ?_⟩
    simp only [e4Poly, e6Poly, deltaPoly, map_neg, map_ofNat]
    ring
  · rw [dimMk_eq 8 (by decide)]; decide
  · rw [dimMk_eq 12 (by decide)]; decide
  · rw [dimMk_eq 16 (by decide)]; decide
  · rw [dimMk_eq 36 (by decide)]; decide
