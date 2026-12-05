import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R1.H1 := by
  intro k N q f hfree
  have hfiber (j : Fin q) :
      ((Finset.Icc 1 N).filter fun x => f x = j).card ≤ Erdos142.r k N := by
    let fiber := (Finset.Icc 1 N).filter fun x => f x = j
    have hcoe : (fiber : Set ℕ) = {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j} := by
      apply Set.ext
      intro x
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_setOf_eq, Set.mem_Icc]
    change fiber.card ≤ Set.IsAPOfLengthFree.maxCard k N
    unfold Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      intro n hn
      rcases hn with ⟨s, hs, _, rfl⟩
      exact Finset.card_le_card hs
    · refine ⟨fiber, Finset.filter_subset _ _, ?_, rfl⟩
      rw [hcoe]
      exact hfree j
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := f) (s := Finset.Icc 1 N) (t := (Finset.univ : Finset (Fin q)))
    (fun x _ => Finset.mem_univ (f x)) (Erdos142.r k N) (fun j _ => hfiber j)
  simpa [Nat.card_Icc, Nat.mul_comm] using hcard
