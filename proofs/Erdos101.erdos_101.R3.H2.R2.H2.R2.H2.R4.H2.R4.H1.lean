import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4
import Mathlib

/-! Double counting of pairs (point of `U`, line spanned by `B` through it): each point lies on at
least two spanned lines, each spanned line carries at most two points, and the number of spanned
lines is at most `|B| (|B| - 1) / 2` because the pairs `(a,b)` and `(b,a)` span the same line. -/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4.H1
  intro B U hcap hcov
  set f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun x => line[ℝ, x.1, x.2] with hf
  set L := B.offDiag.image f with hL
  -- number of lines
  have hLcard : 2 * L.card ≤ B.card * (B.card - 1) := by
    have h := Finset.mul_card_image_le_card (s := B.offDiag) (f := f) (n := 2) (by
      intro l hl
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hl
      rw [Finset.mem_offDiag] at hab
      have hne : (a, b) ≠ (b, a) := fun h => hab.2.2 (Prod.mk.inj h).1
      have : ({(a, b), (b, a)} : Finset _) ⊆ B.offDiag.filter (fun x => f x = f (a, b)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter, Finset.mem_offDiag]
        rcases hx with rfl | rfl
        · exact ⟨⟨hab.1, hab.2.1, hab.2.2⟩, rfl⟩
        · exact ⟨⟨hab.2.1, hab.1, fun h => hab.2.2 h.symm⟩, by simp only [hf]; rw [Set.pair_comm]⟩
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne] at this)
    rw [Finset.offDiag_card, ← hL] at h
    have : B.card * B.card - B.card = B.card * (B.card - 1) := by
      rw [Nat.mul_sub, mul_one]
    omega
  have hlow : ∀ p ∈ U, 2 ≤ (L.filter (fun l => p ∈ l)).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpa, hpc⟩ := hcov p hp
    have h1 : line[ℝ, a, b] ∈ L.filter (fun l => p ∈ l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩, hpa⟩
    have h2 : line[ℝ, c, d] ∈ L.filter (fun l => p ∈ l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, d), by simp [hc, hd, hcd], rfl⟩, hpc⟩
    exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩
  have hup : ∀ l ∈ L, (U.filter (fun p => p ∈ l)).card ≤ 2 := by
    intro l hl
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.mem_offDiag] at hab
    exact hcap a hab.1 b hab.2.1 hab.2.2
  have hdc : ∑ p ∈ U, (L.filter (fun l => p ∈ l)).card = ∑ l ∈ L, (U.filter (fun p => p ∈ l)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : 2 * U.card ≤ ∑ p ∈ U, (L.filter (fun l => p ∈ l)).card := by
    calc 2 * U.card = ∑ p ∈ U, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hlow
  have h2 : ∑ l ∈ L, (U.filter (fun p => p ∈ l)).card ≤ 2 * L.card := by
    calc _ ≤ ∑ l ∈ L, 2 := Finset.sum_le_sum hup
      _ = 2 * L.card := by simp [mul_comm]
  omega
