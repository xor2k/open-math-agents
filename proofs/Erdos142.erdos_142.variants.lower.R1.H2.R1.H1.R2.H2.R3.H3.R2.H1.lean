import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R2
import Mathlib

/-! Behrend's lower bound for sets without three-term progressions.

A 3AP-free subset of `{0, ..., N-1}` shifted by one is a subset of `{1, ..., N}` containing no
non-trivial three-term progression, so `rothNumberNat N ≤ r 3 N`. Behrend's construction gives
`N exp(-4 √(log N)) ≤ rothNumberNat N`, hence the claim with `C = 4`. -/

namespace Erdos142Behrend

open Finset

lemma shift_free (t : Finset ℕ) (ht : ThreeAPFree (t : Set ℕ)) :
    ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  intro u hu ⟨a, d, hcard, heq⟩
  exfalso
  have mem : ∀ n : ℕ, n < 3 → a + n • d ∈ u := by
    intro n hn
    rw [heq]
    exact ⟨n, by exact_mod_cast hn, rfl⟩
  have h0 := hu (mem 0 (by norm_num))
  have h1 := hu (mem 1 (by norm_num))
  have h2 := hu (mem 2 (by norm_num))
  simp only [coe_image, Set.mem_image, mem_coe] at h0 h1 h2
  obtain ⟨x, hx, ex⟩ := h0
  obtain ⟨y, hy, ey⟩ := h1
  obtain ⟨z, hz, ez⟩ := h2
  simp only [smul_eq_mul] at ex ey ez
  have hxyz : x + z = y + y := by omega
  have := ht hx hy hz hxyz
  have hd : d = 0 := by omega
  subst hd
  have hsub : u ⊆ {a} := by
    rw [heq]
    rintro w ⟨n, _, rfl⟩
    simp
  have hle : u.encard ≤ ({a} : Set ℕ).encard := Set.encard_le_encard hsub
  rw [Set.encard_singleton] at hle
  have hc : u.encard = ((3 : ℕ) : ℕ∞) := hcard
  rw [hc] at hle
  norm_num at hle

lemma roth_le_r (N : ℕ) : rothNumberNat N ≤ Erdos142.r 3 N := by
  obtain ⟨t, htN, hcard, ht⟩ := rothNumberNat_spec N
  rw [← hcard, ← card_image_of_injective t (add_left_injective 1)]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    exact (card_le_card hS).trans (by simp)
  · refine ⟨t.image (· + 1), ?_, shift_free t ht, rfl⟩
    intro x hx
    simp only [mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := mem_range.mp (htN hy)
    simp only [mem_Icc]
    omega

end Erdos142Behrend

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R2.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  exact (Behrend.roth_lower_bound).trans (by exact_mod_cast Erdos142Behrend.roth_le_r N)
