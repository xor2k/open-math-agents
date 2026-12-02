import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3
import Mathlib

/-! Low-degree peeling. Fix a threshold `d`. While some point `p` of the current point set has
fewer than `d` incident lines, delete `p` together with all lines through it. Lines avoiding `p`
keep exactly the same points, so they remain four-point lines of the smaller set. Each deletion
loses fewer than `d` lines and there are at most `|V|` deletions, so at most `d |V|` lines are
lost. Taking `d = c |V|` gives the statement. -/

namespace Erdos101Peel

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

lemma lines_erase {V : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, hspan⟩, hcard⟩ := hL
  have haL : a ∈ L := by
    rw [← hspan]; exact mem_affineSpan ℝ (by simp)
  have hbL : b ∈ L := by
    rw [← hspan]; exact mem_affineSpan ℝ (by simp)
  have hset : (L : Set ℝ²) ∩ ((V.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff,
      SetLike.mem_coe, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      rintro rfl; exact hp h1
  refine ⟨⟨a, ?_, b, ?_, hab, hspan⟩, ?_⟩
  · simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨ha, fun h => hp (h ▸ haL)⟩
  · simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨hb, fun h => hp (h ▸ hbL)⟩
  · rw [hset]; exact hcard

lemma peel (d : ℝ) (hd : 0 ≤ d) : ∀ (n : ℕ) (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    V.card = n →
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V' ⊆ V ∧ G' ⊆ G ∧
      (G.card : ℝ) - (G'.card : ℝ) ≤ d * (V.card : ℝ) ∧
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
      (∀ p ∈ V', d ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro V G hV hG
    refine ⟨V, G, subset_rfl, subset_rfl, ?_, hG, ?_⟩
    · simp; positivity
    · intro p hp
      rw [Finset.card_eq_zero.mp hV] at hp
      simp at hp
  | succ n ih =>
    intro V G hV hG
    by_cases hall : ∀ p ∈ V, d ≤ ((G.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨V, G, subset_rfl, subset_rfl, ?_, hG, hall⟩
      simp; positivity
    · push Not at hall
      obtain ⟨p, hpV, hdeg⟩ := hall
      have hV1 : (V.erase p).card = n := by
        rw [Finset.card_erase_of_mem hpV, hV]; rfl
      have hG1 : ∀ L ∈ G.filter (fun L => p ∉ L),
          L ∈ linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²) := by
        intro L hL
        obtain ⟨hLG, hpL⟩ := Finset.mem_filter.mp hL
        exact lines_erase (hG L hLG) hpL
      obtain ⟨V', G', hV'sub, hG'sub, hloss, hlines, hdegs⟩ := ih (V.erase p) _ hV1 hG1
      refine ⟨V', G', hV'sub.trans (Finset.erase_subset _ _),
        hG'sub.trans (Finset.filter_subset _ _), ?_, hlines, hdegs⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := G) (p := fun L => p ∈ L)
      have hsplitR : ((G.filter (fun L => p ∈ L)).card : ℝ) +
          ((G.filter (fun L => ¬ p ∈ L)).card : ℝ) = (G.card : ℝ) := by
        exact_mod_cast hsplit
      have hVc : (V.card : ℝ) = ((V.erase p).card : ℝ) + 1 := by
        rw [hV1, hV]; push_cast; ring
      rw [hVc]
      nlinarith

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H3 := by
  intro c hc V G hG
  obtain ⟨V', G', h1, h2, h3, h4, h5⟩ :=
    peel (c * (V.card : ℝ)) (by positivity) V.card V G rfl hG
  refine ⟨V', G', h1, h2, ?_, h4, h5⟩
  calc (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) * (V.card : ℝ) := h3
    _ = c * (V.card : ℝ) ^ 2 := by ring

end Erdos101Peel

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H3 :=
  Erdos101Peel.main
