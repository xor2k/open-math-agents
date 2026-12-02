import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2
import Mathlib

/-! Greedy deletion: take a largest family of pairwise disjoint bad edge sets inside `U`
and delete their union; the remainder meets no bad edge set entirely, and the union has at most
three elements per family member. -/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2.H1 := by
  intro V I _ _ U edges bad hne hcard hpack
  let Q : Finset I → Prop := fun P => (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧
    (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j))
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset I)).filter Q) Finset.card
    ⟨∅, by simp [Q]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPmem hPmax
  obtain ⟨hP1, hP2⟩ := hPmem
  set W := P.biUnion edges with hW
  have hWcard : W.card ≤ 3 * P.card := by
    calc W.card ≤ ∑ i ∈ P, (edges i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ P, 3 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = 3 * P.card := by simp [mul_comm]
  have hpk := hpack P hP1 hP2
  refine ⟨U \ W, Finset.sdiff_subset, ?_, ?_⟩
  · have : (U \ W).card ≥ U.card - W.card := Finset.le_card_sdiff _ _
    omega
  · intro i hi hb
    have hiU : edges i ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hi hx)).1
    have hdisj : ∀ j ∈ P, Disjoint (edges i) (edges j) := by
      intro j hj
      rw [Finset.disjoint_left]
      intro x hx hxj
      exact (Finset.mem_sdiff.mp (hi hx)).2 (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
    have hiP : i ∉ P := by
      intro h
      obtain ⟨x, hx⟩ := hne i
      exact Finset.disjoint_left.mp (hdisj i h) hx hx
    have hQ : Q (insert i P) := by
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨hiU, hb⟩
        · exact hP1 j hj
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hP2, ?_⟩
        intro j hj _
        exact ⟨hdisj j hj, (hdisj j hj).symm⟩
    have := hPmax _ hQ
    rw [Finset.card_insert_of_notMem hiP] at this
    omega
