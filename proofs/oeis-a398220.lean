import OMAStatements.S_oeis_a398220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hc hH p hp
  by_cases hle : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, fun x hx h0 => ?_⟩
    obtain ⟨hxp, hlt⟩ := hH x hx
    have hd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_dvd_prime_iff_eq hp hxp).1 hd with rfl
    omega
  · by_contra hcon
    push_neg at hcon
    have hsub : Finset.range p ⊆ H.image (fun x => x % p) := by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := hcon r (Finset.mem_range.1 hr)
      exact Finset.mem_image.2 ⟨x, hx, hxr⟩
    have := Finset.card_le_card hsub
    have := Finset.card_image_le (s := H) (f := fun x => x % p)
    simp at *
    omega
