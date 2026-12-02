import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

/-!
# Additive Coboundary Extraction from Four-Cycle Defect Collisions

This file proves `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2`.
-/

open scoped Classical

private lemma exists_le_of_le_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (B : ℝ) (hB : (s.card : ℝ) * B ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, B ≤ f a := by
  by_contra! h
  have hlt : ∑ a ∈ s, f a < ∑ _a ∈ s, B := Finset.sum_lt_sum_of_nonempty hs h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2 := by
  intro κ η hκ hη
  refine ⟨κ * η, mul_pos hκ hη, ?_⟩
  intro X _ E w Q δ hQ hcoll
  by_cases hX : Fintype.card X = 0
  · refine ⟨∅, Finset.empty_subset E, by simp [hX], fun _ => 0, fun _ => 0, by simp⟩
  have hn_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
  have hQ_pos : (0 : ℝ) < Q.card := by
    have : 0 < κ * (Fintype.card X : ℝ) ^ 4 := mul_pos hκ (pow_pos hn_pos 4)
    linarith
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hQ_pos)
  have hsum_coll : (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) =
      ∑ q₁ ∈ Q, ((Q.filter (fun q₂ => δ q₁ = δ q₂)).card : ℝ) := by
    norm_cast
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.card_filter]
  obtain ⟨q₀, _, hq₀⟩ := exists_le_of_le_sum Q hQ_ne
    (fun q₁ => ((Q.filter (fun q₂ => δ q₁ = δ q₂)).card : ℝ)) (η * Q.card) (by
      rw [← hsum_coll]
      nlinarith)
  let Q₀ : Finset ((X × X) × (X × X)) := Q.filter (fun q₂ => δ q₀ = δ q₂)
  have hQ₀_card : (κ * η) * (Fintype.card X : ℝ) ^ 4 ≤ Q₀.card := by
    have h1 : η * (κ * (Fintype.card X : ℝ) ^ 4) ≤ η * Q.card :=
      mul_le_mul_of_nonneg_left hQ hη.le
    linarith
  have hQ₀_sub : Q₀ ⊆ E ×ˢ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hQ₀_sum : (Q₀.card : ℝ) = ∑ e₁ ∈ E, ((E.filter (fun e₂ => (e₁, e₂) ∈ Q₀)).card : ℝ) := by
    norm_cast
    have hfilt : Q₀ = (E ×ˢ E).filter (fun q => q ∈ Q₀) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun hq => ⟨Finset.mem_product.mp (hQ₀_sub hq), hq⟩, fun h => h.2⟩
    conv_lhs => rw [hfilt, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.card_filter]
  have hE_ne : E.Nonempty := by
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    rw [hE_empty, Finset.sum_empty] at hQ₀_sum
    have : 0 < (κ * η) * (Fintype.card X : ℝ) ^ 4 := mul_pos (mul_pos hκ hη) (pow_pos hn_pos 4)
    linarith
  have hE_card : (E.card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by
    have hle : E.card ≤ Fintype.card (X × X) := Finset.card_le_univ E
    rw [Fintype.card_prod] at hle
    have hle' : (E.card : ℝ) ≤ ((Fintype.card X * Fintype.card X : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at hle'
    linarith [sq (Fintype.card X : ℝ)]
  have hE_bound : (E.card : ℝ) * ((κ * η) * (Fintype.card X : ℝ) ^ 2) ≤
      ∑ e₁ ∈ E, ((E.filter (fun e₂ => (e₁, e₂) ∈ Q₀)).card : ℝ) := by
    rw [← hQ₀_sum]
    have hnn : 0 ≤ (κ * η) * (Fintype.card X : ℝ) ^ 2 :=
      mul_nonneg (mul_pos hκ hη).le (sq_nonneg _)
    calc
      (E.card : ℝ) * ((κ * η) * (Fintype.card X : ℝ) ^ 2)
          ≤ (Fintype.card X : ℝ) ^ 2 * ((κ * η) * (Fintype.card X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hE_card hnn
      _ = (κ * η) * (Fintype.card X : ℝ) ^ 4 := by ring
      _ ≤ Q₀.card := hQ₀_card
  obtain ⟨e₁, _, he₁⟩ := exists_le_of_le_sum E hE_ne
    (fun e₁ => ((E.filter (fun e₂ => (e₁, e₂) ∈ Q₀)).card : ℝ))
    ((κ * η) * (Fintype.card X : ℝ) ^ 2) hE_bound
  refine ⟨E.filter (fun e₂ => (e₁, e₂) ∈ Q₀), Finset.filter_subset _ _, he₁,
    fun x => w (x, e₁.2) + δ q₀ - w e₁, fun y => -w (e₁.1, y), ?_⟩
  intro p hp
  have hpQ₀ : (e₁, p) ∈ Q₀ := (Finset.mem_filter.mp hp).2
  have hδ : δ q₀ = δ (e₁, p) := (Finset.mem_filter.mp hpQ₀).2
  dsimp only [δ] at hδ
  linarith
