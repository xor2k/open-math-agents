import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1
import Mathlib

/-! Peeling vertices of low degree while preserving the original incidences of surviving edges. -/

open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1.H1 := by
  classical
  intro W D I t ht
  revert D
  refine Finset.strongInductionOn W ?_
  intro W ih D
  by_cases hgood : ∀ p ∈ W, t ≤ ((D.filter fun u => I u p).card : ℝ)
  · refine ⟨W, ?_, D, ?_, ?_, ?_, hgood⟩
    · intro p hp
      exact hp
    · intro u hu
      exact hu
    · exact sub_le_self _ (mul_nonneg ht (Nat.cast_nonneg _))
    · intro u hu p hp hup
      exact hp
  · push Not at hgood
    obtain ⟨p, hp, hlow⟩ := hgood
    let discarded := D.filter (fun u => I u p)
    let remaining := D \ discarded
    have hdiscarded : discarded ⊆ D := Finset.filter_subset _ _
    have hremaining : remaining ⊆ D := Finset.sdiff_subset
    change (discarded.card : ℝ) < t at hlow
    obtain ⟨V, hV, E, hE, hbound, hkeep, hdegree⟩ :=
      ih (W.erase p) (Finset.erase_ssubset hp) remaining
    refine ⟨V, hV.trans (Finset.erase_subset p W), E,
      hE.trans hremaining, ?_, ?_, hdegree⟩
    · have hcards : (remaining.card : ℝ) + (discarded.card : ℝ) = (D.card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card hdiscarded)
      have hvertices : ((W.erase p).card : ℝ) + 1 = (W.card : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hp)
      calc
        (D.card : ℝ) - t * W.card =
            (remaining.card : ℝ) - t * ((W.erase p).card : ℝ) +
              ((discarded.card : ℝ) - t) := by
                rw [← hcards, ← hvertices, mul_add, mul_one]
                ring
        _ ≤ (E.card : ℝ) := by
          linarith only [hbound, hlow]
    · intro u hu q hq huq
      have hu' : u ∈ D \ discarded := hE hu
      have hmem := Finset.mem_sdiff.mp hu'
      have hqp : q ≠ p := by
        intro heq
        subst q
        exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, huq⟩)
      exact hkeep u hu q (Finset.mem_erase.mpr ⟨hqp, hq⟩) huq
