import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R2
import Mathlib

/-! Core peeling: repeatedly delete a point of degree below `T` together with all quadruples
through it. Each deletion costs fewer than `T` quadruples and the number of surviving points
drops by one, so in total at most `T` times the initial number of points is deleted. -/

namespace PeelCore

open Finset
open scoped Classical

variable {α : Type*}

/-- the points occurring in a set of quadruples -/
noncomputable def supp (Q : Finset (α × α × α × α)) : Finset α :=
  Q.biUnion (fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2})

lemma mem_supp {Q : Finset (α × α × α × α)} {p : α} :
    p ∈ supp Q ↔ ∃ q ∈ Q, p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2 := by
  unfold supp
  simp [Finset.mem_biUnion]

lemma peel (T : ℝ) (hT : 0 ≤ T) :
    ∀ (n : ℕ) (Q : Finset (α × α × α × α)), Q.card = n →
    ∃ Q' ⊆ Q, (∀ p ∈ supp Q', T ≤ ((Q'.filter
        (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ)) ∧
      (Q.card : ℝ) - Q'.card ≤ T * (supp Q).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hn
    by_cases hall : ∀ p ∈ supp Q, T ≤ ((Q.filter
        (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ)
    · refine ⟨Q, subset_rfl, hall, ?_⟩
      have : 0 ≤ T * ((supp Q).card : ℝ) := by positivity
      linarith
    · push Not at hall
      obtain ⟨p, hp, hlt⟩ := hall
      set Q1 := Q.filter (fun q => ¬ (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)) with hQ1
      set D := Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) with hD
      have hcard : D.card + Q1.card = Q.card := Finset.card_filter_add_card_filter_not _
      have hDpos : 0 < D.card := by
        obtain ⟨q, hq, hq2⟩ := mem_supp.mp hp
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2⟩⟩
      have hsupp : supp Q1 ⊆ (supp Q).erase p := by
        intro x hx
        obtain ⟨q, hq, hx2⟩ := mem_supp.mp hx
        have hq' := Finset.mem_filter.mp hq
        refine Finset.mem_erase.mpr ⟨?_, mem_supp.mpr ⟨q, hq'.1, hx2⟩⟩
        rintro rfl
        exact hq'.2 hx2
      have hsc : (supp Q1).card + 1 ≤ (supp Q).card := by
        have := Finset.card_le_card hsupp
        rw [Finset.card_erase_of_mem hp] at this
        have h0 : 0 < (supp Q).card := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      obtain ⟨Q', hsub, hdeg, hrem⟩ := ih Q1.card (by omega) Q1 rfl
      refine ⟨Q', hsub.trans (Finset.filter_subset _ _), hdeg, ?_⟩
      have hscR : ((supp Q1).card : ℝ) + 1 ≤ (supp Q).card := by exact_mod_cast hsc
      have hcR : (D.card : ℝ) + Q1.card = Q.card := by exact_mod_cast hcard
      nlinarith

end PeelCore

open PeelCore in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1
  intro η hη hη12 A B Q hAB hQ hcard
  set S : ℝ := ((A.card + B.card : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨Q', hQ'Q, hdeg, hrem⟩ := peel ((1 / 32 : ℝ) * η * S) (by positivity) _ Q rfl
  have hsuppcard : ((supp Q).card : ℝ) ≤ S := by
    have : supp Q ⊆ A ∪ B := by
      intro x hx
      obtain ⟨q, hq, hx2⟩ := mem_supp.mp hx
      have := hQ q hq
      rcases hx2 with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ this.1
      · exact Finset.mem_union_right _ this.2.2.1
      · exact Finset.mem_union_right _ this.2.2.2
      · exact Finset.mem_union_left _ this.2.1
    have h2 := (Finset.card_le_card this).trans (Finset.card_union_le A B)
    rw [hS]; exact_mod_cast h2
  refine ⟨Q'.image (fun q => q.1) ∪ Q'.image (fun q => q.2.2.2),
    Q'.image (fun q => q.2.1) ∪ Q'.image (fun q => q.2.2.1), Q', ?_, ?_, hQ'Q, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (hQ q (hQ'Q hq)).1
    · exact (hQ q (hQ'Q hq)).2.1
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (hQ q (hQ'Q hq)).2.2.1
    · exact (hQ q (hQ'Q hq)).2.2.2
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inl ⟨q, hq, rfl⟩, Or.inr ⟨q, hq, rfl⟩, Or.inl ⟨q, hq, rfl⟩, Or.inr ⟨q, hq, rfl⟩⟩
  · have h1 : (supp Q).card * ((1 / 32 : ℝ) * η * S) ≤ S * ((1 / 32 : ℝ) * η * S) :=
      mul_le_mul_of_nonneg_right hsuppcard (by positivity)
    have e : S * ((1 / 32 : ℝ) * η * S) = (1 / 32 : ℝ) * η * S ^ 2 := by ring
    have e2 : ((1 / 32 : ℝ) * η * S) * ((supp Q).card : ℝ) = (supp Q).card * ((1 / 32 : ℝ) * η * S) := by ring
    have e3 : (1 / 16 : ℝ) * η * S ^ 2 = (1 / 32 : ℝ) * η * S ^ 2 + (1 / 32 : ℝ) * η * S ^ 2 := by ring
    linarith
  · intro p hp
    have hmem : p ∈ supp Q' := by
      apply mem_supp.mpr
      simp only [Finset.mem_union, Finset.mem_image] at hp
      rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨q, hq, Or.inl rfl⟩
      · exact ⟨q, hq, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨q, hq, Or.inr (Or.inl rfl)⟩
      · exact ⟨q, hq, Or.inr (Or.inr (Or.inl rfl))⟩
    convert hdeg p hmem
