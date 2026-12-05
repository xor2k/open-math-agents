import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2.H1 := by
  classical
  unfold H1
  intro U A p d hpoints hd hcount
  revert A
  refine Finset.strongInductionOn U ?_
  intro V ih E hpoints hcount
  by_cases hcore : ∀ L ∈ E, ∀ i,
      d < ((E.filter (fun M => ∃ j, p M j = p L i)).card : ℝ)
  · have hpos : (0 : ℝ) < (E.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hd (Nat.cast_nonneg _)) hcount
    have hne : E.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast hpos
    refine ⟨E, ?_, hne, hcore⟩
    intro M hM
    exact hM
  · push_neg at hcore
    obtain ⟨L, hL, i, hi⟩ := hcore
    let x := p L i
    let incident := fun M => ∃ j, p M j = x
    let V' := V.erase x
    let E' := E.filter (fun M => ¬ incident M)
    have hx : x ∈ V := hpoints L hL i
    have hsub : E' ⊆ E := Finset.filter_subset _ _
    have hpoints' : ∀ M ∈ E', ∀ j, p M j ∈ V' := by
      intro M hM j
      change M ∈ E.filter (fun N => ¬ incident N) at hM
      have hkeep := Finset.mem_filter.mp hM
      exact Finset.mem_erase.mpr
        ⟨fun he => hkeep.2 ⟨j, he⟩, hpoints M hkeep.1 j⟩
    have hVcard : V'.card + 1 = V.card := Finset.card_erase_add_one hx
    have hEcard : (E.filter incident).card + E'.card = E.card := by
      apply Finset.card_filter_add_card_filter_not
    have hVreal : (V'.card : ℝ) + 1 = (V.card : ℝ) := by
      exact_mod_cast hVcard
    have hEreal : ((E.filter incident).card : ℝ) + (E'.card : ℝ) =
        (E.card : ℝ) := by
      exact_mod_cast hEcard
    have hdegree : ((E.filter incident).card : ℝ) ≤ d := hi
    have hcount' : d * (V'.card : ℝ) < (E'.card : ℝ) := by
      rw [← hVreal, mul_add, mul_one] at hcount
      linarith only [hcount, hEreal, hdegree]
    obtain ⟨B, hBE', hB, hBcore⟩ :=
      ih V' (Finset.erase_ssubset hx) E' hpoints' hcount'
    refine ⟨B, ?_, hB, hBcore⟩
    intro M hM
    exact hsub (hBE' hM)
