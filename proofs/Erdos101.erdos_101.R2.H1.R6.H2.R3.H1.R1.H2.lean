import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1.H2 := by
  classical
  unfold H2
  intro V inst P g m C hm h
  let S : Finset V := Finset.univ.filter P
  let fiber (a : ℝˣ) : Finset V := S.filter fun t => g t = a
  let K : Finset ℝˣ := (S.image g).filter fun a => m ≤ (fiber a).card
  have hex : ∀ a : ℝˣ, ∃ E ⊆ fiber a, E.card = min m (fiber a).card := by
    intro a
    exact Finset.exists_subset_card_eq (min_le_right m (fiber a).card)
  choose E hEsub hEcard using hex
  have hmem {a : ℝˣ} {t : V} (ht : t ∈ E a) : t ∈ S ∧ g t = a :=
    Finset.mem_filter.mp (hEsub a ht)
  let F : Finset V := (S.image g).biUnion E
  have hFcard : F.card ≤ C * m := by
    apply h F
    · intro t ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp (hmem hta).1).2
    · intro a
      have hsub : F.filter (fun t => g t = a) ⊆ E a := by
        intro t ht
        obtain ⟨htF, hta⟩ := Finset.mem_filter.mp ht
        obtain ⟨b, _, htb⟩ := Finset.mem_biUnion.mp htF
        have hba : b = a := (hmem htb).2.symm.trans hta
        simpa only [hba] using htb
      exact (Finset.card_le_card hsub).trans (by
        rw [hEcard]
        exact min_le_left _ _)
  have hdis : (K : Set ℝˣ).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro t hta htb
    exact hab ((hmem hta).2.symm.trans (hmem htb).2)
  have hcardK : (K.biUnion E).card = K.card * m := by
    rw [Finset.card_biUnion hdis]
    apply Finset.sum_const_nat
    intro a ha
    rw [hEcard, min_eq_left (Finset.mem_filter.mp ha).2]
  have hKsub : K.biUnion E ⊆ F := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨a, (Finset.mem_filter.mp ha).1, hta⟩
  have hKm : K.card * m ≤ C * m := by
    rw [← hcardK]
    exact (Finset.card_le_card hKsub).trans hFcard
  refine ⟨K, Nat.le_of_mul_le_mul_right hKm hm, F, hFcard, ?_⟩
  intro t htP htK
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htP⟩
  have himage : g t ∈ S.image g := Finset.mem_image_of_mem g htS
  have hsmall : (fiber (g t)).card ≤ m := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hlarge
    exact htK (Finset.mem_filter.mpr ⟨himage, hlarge⟩)
  have hfull : E (g t) = fiber (g t) := by
    apply Finset.eq_of_subset_of_card_le (hEsub (g t))
    rw [hEcard, min_eq_right hsmall]
  refine Finset.mem_biUnion.mpr ⟨g t, himage, ?_⟩
  rw [hfull]
  exact Finset.mem_filter.mpr ⟨htS, rfl⟩
