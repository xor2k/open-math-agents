import OMAStatements.S_mo_84207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS h
  have hm : ∀ m ∈ S, m ≠ 0 := by
    intro m hm; have := Finset.mem_Icc.1 (hS hm); omega
  have hmaps : ∀ m ∈ S, m / 2 ^ (m.factorization 2) ∈ (Finset.Icc 1 n).filter Odd := by
    intro m hmS
    have hmn := Finset.mem_Icc.1 (hS hmS)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.ordCompl_pos 2 (hm m hmS), le_trans (Nat.div_le_self _ _) hmn.2⟩, ?_⟩
    have hc := Nat.coprime_ordCompl Nat.prime_two (hm m hmS)
    exact (Nat.coprime_two_left.1 hc)
  have hc : ((Finset.Icc 1 n).filter Odd).card ≤ (n+1)/2 := by
    calc _ ≤ ((Finset.range ((n+1)/2)).image (fun i => 2*i+1)).card := by
          apply Finset.card_le_card
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          obtain ⟨⟨h1, h2⟩, k, hk⟩ := hm
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨k, by omega, by omega⟩
      _ ≤ _ := by simpa using Finset.card_image_le (s := Finset.range ((n+1)/2)) (f := fun i => 2*i+1)
  obtain ⟨a, ha, b, hb, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (lt_of_le_of_lt hc h) hmaps
  have ea' : 2 ^ a.factorization 2 * (b / 2 ^ b.factorization 2) = a := by
    rw [← hab]; exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have eb' : 2 ^ b.factorization 2 * (b / 2 ^ b.factorization 2) = b :=
    Nat.ordProj_mul_ordCompl_eq_self b 2
  rcases le_total (a.factorization 2) (b.factorization 2) with hle | hle
  · refine ⟨a, ha, b, hb, hne, ?_⟩
    have := Nat.mul_dvd_mul_right (pow_dvd_pow 2 hle) (b / 2 ^ b.factorization 2)
    rwa [ea', eb'] at this
  · refine ⟨b, hb, a, ha, hne.symm, ?_⟩
    have := Nat.mul_dvd_mul_right (pow_dvd_pow 2 hle) (b / 2 ^ b.factorization 2)
    rwa [ea', eb'] at this
