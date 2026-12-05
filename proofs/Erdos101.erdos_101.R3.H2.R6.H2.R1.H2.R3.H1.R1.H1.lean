import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1
open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1.H1 := by
  classical
  unfold H1
  intro s n U A hn hU hA hdensity
  have erase_preserves (W : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²)
      (hp : p ∉ L) (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
      L ∈ linesWithPointsFor 4 (W.erase p : Set ℝ²) := by
    simp only [linesWithPointsFor, Set.mem_setOf_eq] at hL ⊢
    obtain ⟨⟨a, ha, b, hb, hab, hspan⟩, hcount⟩ := hL
    have hpair : ({a, b} : Set ℝ²) ⊆ (L : Set ℝ²) := by
      subst L
      exact subset_affineSpan ℝ _
    have hkeep {x : ℝ²} (hxL : x ∈ L) (hxW : x ∈ W) : x ∈ W.erase p := by
      apply Finset.mem_erase.mpr
      refine ⟨?_, hxW⟩
      intro hxp
      subst x
      exact hp hxL
    have htrace :
        (L : Set ℝ²) ∩ (W.erase p : Set ℝ²) = (L : Set ℝ²) ∩ (W : Set ℝ²) := by
      apply Set.ext
      intro x
      change (x ∈ L ∧ x ∈ W.erase p) ↔ (x ∈ L ∧ x ∈ W)
      constructor
      · rintro ⟨hxL, hxW⟩
        exact ⟨hxL, Finset.mem_of_mem_erase hxW⟩
      · rintro ⟨hxL, hxW⟩
        exact ⟨hxL, hkeep hxL hxW⟩
    refine ⟨⟨a, hkeep (hpair (by simp)) ha, b, hkeep (hpair (by simp)) hb,
      hab, hspan⟩, ?_⟩
    simpa only [htrace] using hcount
  have peel :
      ∀ (W : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
        0 < 4 * s * B.card →
        n * W.card ≤ 4 * s * B.card →
        ∃ V ⊆ W, V.Nonempty ∧ ∃ E ⊆ B,
          (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
          ∀ p ∈ V, n ≤ 4 * s * (E.filter (fun L => p ∈ L)).card := by
    intro W
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      intro B hlines hpositive hbound
      by_cases hgood : ∀ p ∈ W, n ≤ 4 * s * (B.filter (fun L => p ∈ L)).card
      · have hB : B.Nonempty := Finset.card_ne_zero.mp (by
          intro hzero
          simpa [hzero] using hpositive)
        obtain ⟨L, hL⟩ := hB
        have hWL := hlines L hL
        simp only [linesWithPointsFor, Set.mem_setOf_eq] at hWL
        obtain ⟨⟨a, ha, _⟩, _⟩ := hWL
        exact ⟨W, Finset.Subset.refl W, ⟨a, ha⟩, B, Finset.Subset.refl B,
          hlines, hgood⟩
      · push_neg at hgood
        obtain ⟨p, hp, hlow⟩ := hgood
        let incident := B.filter (fun L => p ∈ L)
        let remaining := B \ incident
        change 4 * s * incident.card < n at hlow
        have hincident : incident ⊆ B := Finset.filter_subset _ _
        have hsplit : remaining.card + incident.card = B.card :=
          Finset.card_sdiff_add_card_eq_card hincident
        have hsize : (W.erase p).card + 1 = W.card := Finset.card_erase_add_one hp
        have hstrict : n * (W.erase p).card < 4 * s * remaining.card := by
          simp only [← hsize, ← hsplit, Nat.mul_add, Nat.mul_one] at hbound
          omega
        have hremain : ∀ L ∈ remaining, L ∈ linesWithPointsFor 4 (W.erase p : Set ℝ²) := by
          intro L hL
          change L ∈ B \ incident at hL
          obtain ⟨hLB, hLnot⟩ := Finset.mem_sdiff.mp hL
          have hpL : p ∉ L := by
            intro hpL
            apply hLnot
            change L ∈ B.filter (fun K => p ∈ K)
            exact Finset.mem_filter.mpr ⟨hLB, hpL⟩
          exact erase_preserves W p L hpL (hlines L hLB)
        obtain ⟨V, hV, hVne, E, hE, hElines, hdegree⟩ :=
          ih (W.erase p) (Finset.erase_ssubset hp) remaining hremain
            (lt_of_le_of_lt (Nat.zero_le _) hstrict) hstrict.le
        have hremaining_subset : remaining ⊆ B := Finset.sdiff_subset
        exact ⟨V, hV.trans (Finset.erase_subset p W), hVne, E,
          hE.trans hremaining_subset, hElines, hdegree⟩
  have hbound : n * U.card ≤ 4 * s * A.card := by
    calc
      n * U.card ≤ n * n := Nat.mul_le_mul_left n hU
      _ = n ^ 2 := (pow_two n).symm
      _ ≤ 4 * s * A.card := hdensity
  exact peel U A hA (lt_of_lt_of_le (pow_pos hn 2) hdensity) hbound
