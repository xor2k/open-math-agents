import OMAStatements.S_oeis_a259560

open OMA.S_oeis_a259560

theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro q k hq _ hk hkq hp
  let p := 2 * k * q + 1
  change p.Prime at hp
  change PrimePartitionable (p + q)
  have hq₂ := hq.two_le
  have hqk : 2 * k + 3 ≤ q := by omega
  have hqgt : 2 < q := by omega
  have hqp : q < p := by
    have h := Nat.mul_le_mul_right q (show 1 ≤ 2 * k by omega)
    dsimp [p]
    simpa only [one_mul, Nat.lt_succ_iff] using h
  have hqbound : p + q < q * q := by
    have h := Nat.mul_le_mul_right q hqk
    dsimp [p]
    nlinarith only [h, hqgt]
  let P1 : Finset ℕ := {q, p}
  let P2 : Finset ℕ := (Finset.range (p + q)).filter
    (fun r => r.Prime ∧ r ≠ q ∧ r ≠ p)
  have hq₁ : q ∈ P1 := by simp [P1]
  have hp₁ : p ∈ P1 := by simp [P1]
  have h₂ : 2 ∈ P2 := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, by omega, by omega⟩
  refine ⟨P1, P2, ?_, ?_, ?_⟩
  · intro r
    simp only [P1, P2, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((rfl | rfl) | ⟨hlt, hr, _, _⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hp, by omega⟩
      · exact ⟨hr, hlt⟩
    · rintro ⟨hr, hlt⟩
      by_cases hrq : r = q
      · exact Or.inl (Or.inl hrq)
      by_cases hrp : r = p
      · exact Or.inl (Or.inr hrp)
      exact Or.inr ⟨hlt, hr, hrq, hrp⟩
  · rw [Finset.disjoint_left]
    intro r hr hr'
    have h := (Finset.mem_filter.mp hr').2.2
    rcases (show r = q ∨ r = p by simpa [P1] using hr) with hq' | hp'
    · exact h.1 hq'
    · exact h.2 hp'
  · intro a ha ham _
    let b := p + q - a
    change ∃ p1 ∈ P1, ∃ p2 ∈ P2, p1 ∣ a ∨ p2 ∣ b
    have hab : a + b = p + q := by dsimp [b]; omega
    have hb : 0 < b := by omega
    have hbm : b < p + q := by omega
    by_cases hb₁ : b = 1
    · refine ⟨q, hq₁, 2, h₂, Or.inl ⟨2 * k + 1, ?_⟩⟩
      dsimp [p] at hab
      nlinarith only [hab, hb₁]
    by_cases hbp : p ∣ b
    · obtain ⟨c, hc⟩ := hbp
      have hcp : c < 2 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left p h
        omega
      have hcp₀ : c ≠ 0 := by
        intro hz
        simp [hz] at hc
        omega
      have hbe : b = p := by simpa [show c = 1 by omega] using hc
      exact ⟨q, hq₁, 2, h₂, Or.inl (by rw [show a = q by omega])⟩
    by_cases hbe : b = q
    · exact ⟨p, hp₁, 2, h₂, Or.inl (by rw [show a = p by omega])⟩
    have hdiv :
        ∃ r, r.Prime ∧ r ∣ b ∧ r ≠ q ∧ r ≠ p := by
      by_cases hbq : q ∣ b
      · obtain ⟨c, hc⟩ := hbq
        have hcq : c < q := by
          by_contra! h
          have hmul := Nat.mul_le_mul_left q h
          omega
        have hc₁ : c ≠ 1 := by
          intro h
          apply hbe
          simpa [h] using hc
        obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc₁
        have hcpos : 0 < c := by
          by_contra! h
          simp [show c = 0 by omega] at hc
          omega
        have hrle := Nat.le_of_dvd hcpos hrc
        exact ⟨r, hr, hc ▸ dvd_mul_of_dvd_right hrc q, by omega, by omega⟩
      · obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd hb₁
        exact ⟨r, hr, hrb, fun h => hbq (h ▸ hrb), fun h => hbp (h ▸ hrb)⟩
    obtain ⟨r, hr, hrb, hrq, hrp⟩ := hdiv
    have hrl := (Nat.le_of_dvd hb hrb).trans_lt hbm
    have hr₂ : r ∈ P2 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hrl, hr, hrq, hrp⟩
    exact ⟨q, hq₁, r, hr₂, Or.inr hrb⟩
