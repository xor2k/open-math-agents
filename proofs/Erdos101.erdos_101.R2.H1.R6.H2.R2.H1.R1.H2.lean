import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1.H2 := by
  unfold H2
  intro X inst T bad hBound
  classical
  let supported : Finset X → Prop := fun E =>
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, E = {u, v, w} ∧ bad u v w
  let packing : Finset (Finset X) → Prop := fun M =>
    (∀ E ∈ M, supported E) ∧
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j)
  have support_subset (E : Finset X) (hE : supported E) : E ⊆ T := by
    rcases hE with ⟨u, hu, v, hv, w, hw, rfl, _⟩
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hu (And.intro hv hw)
  have support_card (E : Finset X) (hE : supported E) : E.card ≤ 3 := by
    rcases hE with ⟨u, _, v, _, w, _, rfl, _⟩
    exact Finset.card_le_three
  let packings := T.powerset.powerset.filter packing
  have mem_packings (M : Finset (Finset X)) : M ∈ packings ↔ packing M := by
    change M ∈ T.powerset.powerset.filter packing ↔ packing M
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    intro E hE
    exact Finset.mem_powerset.mpr (support_subset E (h.1 E hE))
  have packings_nonempty : packings.Nonempty := by
    refine ⟨∅, (mem_packings ∅).2 ?_⟩
    simp [packing]
  obtain ⟨M, hM, hMax⟩ :=
    Finset.exists_max_image packings Finset.card packings_nonempty
  have hPacking := (mem_packings M).1 hM
  let C := M.biUnion id
  let U := T \ C
  have hCT : C ⊆ T := by
    change M.biUnion id ⊆ T
    exact Finset.biUnion_subset.mpr (fun E hE => support_subset E (hPacking.1 E hE))
  have hUT : U ⊆ T := Finset.sdiff_subset
  have hCcard : C.card ≤ M.card * 3 := by
    calc
      C.card ≤ Finset.sum M Finset.card :=
        Finset.card_biUnion_le (s := M) (t := id)
      _ ≤ Finset.sum M (fun _ => 3) :=
        Finset.sum_le_sum (fun E hE => support_card E (hPacking.1 E hE))
      _ = M.card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
  have hUcard : U.card + C.card = T.card :=
    Finset.card_sdiff_add_card_eq_card hCT
  have hMcard : 6 * M.card ≤ T.card := hBound M hPacking.1 hPacking.2
  refine ⟨U, hUT, ?_, ?_⟩
  · omega
  · intro u hu v hv w hw hbad
    let E : Finset X := {u, v, w}
    have huE : u ∈ E := by simp [E]
    have hEU : E ⊆ U := by
      simpa only [E, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hu (And.intro hv hw)
    have hES : supported E :=
      ⟨u, hUT hu, v, hUT hv, w, hUT hw, rfl, hbad⟩
    have hDisjoint (F : Finset X) (hF : F ∈ M) : Disjoint E F := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxF
      have hxU : x ∈ T \ C := hEU hxE
      have hxC : x ∈ C := Finset.mem_biUnion.mpr ⟨F, hF, hxF⟩
      exact (Finset.mem_sdiff.mp hxU).2 hxC
    have hEnot : E ∉ M := by
      intro hEM
      exact Finset.disjoint_left.mp (hDisjoint E hEM) huE huE
    have hInsert : packing (insert E M) := by
      constructor
      · intro F hF
        rcases Finset.mem_insert.mp hF with hFE | hFM
        · rw [hFE]
          exact hES
        · exact hPacking.1 F hFM
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (hij rfl).elim
          · exact hDisjoint j hj
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (hDisjoint i hi).symm
          · exact hPacking.2 i hi j hj hij
    have hLe := hMax (insert E M) ((mem_packings (insert E M)).2 hInsert)
    change (insert E M).card ≤ M.card at hLe
    rw [Finset.card_insert_of_notMem hEnot] at hLe
    omega
