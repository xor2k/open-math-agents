import OMAReductions.R_oeis_a390730_R1
import Mathlib

namespace OMA.A390730R1H1

open OMA.S_oeis_a390730
open scoped Pointwise

private lemma practical_of_subset_sums {n : ℕ} (hn : 0 < n)
    (h : Finset.range (n + 1) ⊆ n.divisors.powerset.image (fun s => ∑ d ∈ s, d)) :
    IsPractical n := by
  refine ⟨hn, fun m hm => ?_⟩
  obtain ⟨s, hs, hsum⟩ := Finset.mem_image.mp (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private def roots : Finset ℕ := {0, 1, 2, 3, 4, 6, 8, 9, 10}

private lemma root_mem_S {r : ℕ} (hr : r ∈ roots) : r ∈ S := by
  simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals exact Or.inr (practical_of_subset_sums (by decide) (by decide +kernel))

private def squares : Finset ℕ := roots.image (fun r => r ^ 2)

private def admissible (n : ℕ) : Prop :=
  n % 4 = 0 ∨ n % 4 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4

private instance (n : ℕ) : Decidable (admissible n) := by
  unfold admissible
  infer_instance

set_option maxRecDepth 4096 in
/-- Pair the four squares and check coverage by sums of the two pairs. -/
private lemma coverage : (Finset.range 201).filter admissible ⊆
    (squares + squares) + (squares + squares) := by
  decide +kernel

private lemma square_witness {a : ℕ} (ha : a ∈ squares) : ∃ r ∈ S, r ^ 2 = a := by
  obtain ⟨r, hr, hsq⟩ := Finset.mem_image.mp ha
  exact ⟨r, root_mem_S hr, hsq⟩

end OMA.A390730R1H1

open OMA.A390730R1H1 in
open scoped Pointwise in
theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  intro n hn hmod
  have hn' : n ∈ (Finset.range 201).filter admissible :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hmod⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (coverage hn')
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp hq
  obtain ⟨w, hw, rfl⟩ := square_witness ha
  obtain ⟨x, hx, rfl⟩ := square_witness hb
  obtain ⟨y, hy, rfl⟩ := square_witness hc
  obtain ⟨z, hz, rfl⟩ := square_witness hd
  exact ⟨w, hw, x, hx, y, hy, z, hz, (Nat.add_assoc _ _ _).symm⟩
