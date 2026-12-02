import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-! A minimum-degree core for a finite family of four-point lines. -/

open EuclideanGeometry
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro c hc V G hG
  let d : ℝ := c * (V.card : ℝ)
  -- Keep the degree threshold fixed and bound the loss by the current number of points times d.
  have peel : ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ (T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
        T ⊆ S ∧ B ⊆ A ∧
        (A.card : ℝ) - (B.card : ℝ) ≤ d * (S.card : ℝ) ∧
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
        (∀ p ∈ T, d ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro S
    refine S.strongInductionOn ?_
    intro S ih A hA
    by_cases hdeg : ∀ p ∈ S, d ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨S, A, le_rfl, le_rfl, ?_, hA, hdeg⟩
      rw [sub_self]
      dsimp [d]
      positivity
    push Not at hdeg
    obtain ⟨p, hp, hpdeg⟩ := hdeg
    let A₀ := A.filter (fun L => p ∉ L)
    have hA₀ : ∀ L ∈ A₀, L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨⟨a, ha, b, hb, hab, hspan⟩, hcard⟩ := hA L hLA
      have keep {x : ℝ²} (hx : x ∈ S) (hxL : x ∈ L) : x ∈ S.erase p :=
        Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hxL), hx⟩
      have hinter : (↑L : Set ℝ²) ∩ (↑(S.erase p) : Set ℝ²) =
          (↑L : Set ℝ²) ∩ (↑S : Set ℝ²) := by
        ext x
        exact ⟨fun hx => ⟨hx.1, Finset.mem_of_mem_erase hx.2⟩,
          fun hx => ⟨hx.1, keep hx.2 hx.1⟩⟩
      have haL : a ∈ L := by
        rw [← hspan]
        exact subset_affineSpan ℝ _ (by simp)
      have hbL : b ∈ L := by
        rw [← hspan]
        exact subset_affineSpan ℝ _ (by simp)
      exact ⟨⟨a, keep ha haL, b, keep hb hbL, hab, hspan⟩, by rw [hinter, hcard]⟩
    obtain ⟨T, B, hT, hB, hloss, hB₄, hBdeg⟩ :=
      ih (S.erase p) (Finset.erase_ssubset hp) A₀ hA₀
    refine ⟨T, B, hT.trans (Finset.erase_subset _ _),
      hB.trans (Finset.filter_subset _ _), ?_, hB₄, hBdeg⟩
    have hlines : ((A.filter (fun L => p ∈ L)).card : ℝ) + (A₀.card : ℝ) =
        (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
    have hpoints : ((S.erase p).card : ℝ) + 1 = (S.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hp
    calc
      (A.card : ℝ) - (B.card : ℝ) =
          ((A.filter (fun L => p ∈ L)).card : ℝ) + ((A₀.card : ℝ) - (B.card : ℝ)) := by
        linarith only [hlines]
      _ ≤ d + d * ((S.erase p).card : ℝ) := add_le_add hpdeg.le hloss
      _ = d * (S.card : ℝ) := by rw [← hpoints, mul_add, mul_one, add_comm]
  obtain ⟨V', G', hV', hG', hloss, hG'₄, hdeg⟩ := peel V G hG
  refine ⟨V', G', hV', hG', ?_, hG'₄, hdeg⟩
  simpa only [d, pow_two, mul_assoc] using hloss
