import OMAStatements.S_mo_164983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  have hfin : Fintype G := Fintype.ofFinite G
  have hc : Fintype.card G = 4 := by rw [← Nat.card_eq_fintype_card]; exact h
  have key : ∀ g : G, orderOf g ∣ 4 := fun g => hc ▸ orderOf_dvd_card
  have e4 : IsCyclic G → ¬ IsKleinFour G := by
    intro hcy hk
    have h1 := IsCyclic.exponent_eq_card (α := G)
    have h2 := IsKleinFour.exponent_two (G := G)
    rw [h2, h] at h1
    omega
  refine ⟨?_, fun ⟨a, b⟩ => e4 a b⟩
  by_cases hex : ∃ g : G, orderOf g = 4
  · left
    obtain ⟨g, hg⟩ := hex
    exact isCyclic_of_orderOf_eq_card g (by rw [hg, h])
  · right
    push Not at hex
    have hsq : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have hd := key g
      have : orderOf g ∣ 2 := by
        have : orderOf g ∈ Nat.divisors 4 := by simp [hd]
        have h4 : Nat.divisors 4 = {1, 2, 4} := by decide
        rw [h4] at this
        simp at this
        rcases this with h1 | h1 | h1
        · rw [h1]; norm_num
        · rw [h1]
        · exact absurd h1 (hex g)
      exact orderOf_dvd_iff_pow_eq_one.mp this
    refine ⟨h, ?_⟩
    have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
    have hne : Monoid.exponent G ≠ 1 := by
      intro h1
      have hs : Subsingleton G := ⟨fun a b => by
        have ha := Monoid.pow_exponent_eq_one a
        have hb := Monoid.pow_exponent_eq_one b
        rw [h1, pow_one] at ha hb
        rw [ha, hb]⟩
      have := Nat.card_of_subsingleton (1 : G)
      omega
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact absurd h1 hne
    · exact h1
