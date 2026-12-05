import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1
import Mathlib

/-! A greedy packing of finite sets of size at most three. -/

open OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro α β S F d hd
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hsize hdegree
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
  · exact ⟨∅, by simp⟩
  let B := (F a).biUnion (fun L => S.filter (fun t => L ∈ F t))
  let D := insert a B
  let T := S \ D
  have memB {t : α} : t ∈ B ↔ ∃ L ∈ F a, t ∈ S ∧ L ∈ F t := by
    simp only [B, Finset.mem_biUnion, Finset.mem_filter]
  have hBcard : B.card ≤ 3 * d := by
    calc
      B.card ≤ ∑ L ∈ F a, (S.filter (fun t => L ∈ F t)).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _L ∈ F a, d := Finset.sum_le_sum (fun L _ => hdegree L)
      _ = (F a).card * d := by simp
      _ ≤ 3 * d := Nat.mul_le_mul_right d (hsize a ha)
  have hDcard : D.card ≤ 3 * d := by
    rcases Finset.eq_empty_or_nonempty (F a) with h | ⟨L, hL⟩
    · have hone : 1 ≤ 3 * d := by omega
      simpa [D, B, h] using hone
    · have haB : a ∈ B := memB.mpr ⟨L, hL, ha, hL⟩
      simpa only [D, Finset.insert_eq_of_mem haB] using hBcard
  have hDS : D ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htB
    · exact ha
    · obtain ⟨L, hL, htS, hLt⟩ := memB.mp htB
      exact htS
  have haD : a ∈ D := by simp [D]
  have hTS : T ⊆ S := fun _ ht => (Finset.mem_sdiff.mp ht).1
  have haNotT : a ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 haD
  have hTlt : T ⊂ S := by
    change T < S
    refine lt_of_le_not_ge hTS ?_
    intro hST
    exact haNotT (hST ha)
  have hdisjoint (t : α) (ht : t ∈ T) : Disjoint (F a) (F t) := by
    apply Finset.disjoint_left.mpr
    intro L hLa hLt
    have htB : t ∈ B := memB.mpr ⟨L, hLa, hTS ht, hLt⟩
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_insert.mpr (Or.inr htB))
  have hdegreeT (L : β) : (T.filter (fun t => L ∈ F t)).card ≤ d := by
    calc
      (T.filter (fun t => L ∈ F t)).card ≤ (S.filter (fun t => L ∈ F t)).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨htT, hLt⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hTS htT, hLt⟩
      _ ≤ d := hdegree L
  obtain ⟨M, hMT, hM, hMcard⟩ :=
    ih T hTlt (fun t ht => hsize t (hTS ht)) hdegreeT
  refine ⟨insert a M, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htM
    · exact ha
    · exact hTS (hMT htM)
  · intro t ht u hu hne
    rcases Finset.mem_insert.mp ht with rfl | htM
    · rcases Finset.mem_insert.mp hu with rfl | huM
      · exact (hne rfl).elim
      · exact hdisjoint u (hMT huM)
    · rcases Finset.mem_insert.mp hu with rfl | huM
      · exact (hdisjoint t (hMT htM)).symm
      · exact hM t htM u huM hne
  · have haM : a ∉ M := fun ht => haNotT (hMT ht)
    calc
      S.card = T.card + D.card := (Finset.card_sdiff_add_card_eq_card hDS).symm
      _ ≤ M.card * (3 * d) + 3 * d := Nat.add_le_add hMcard hDcard
      _ = (insert a M).card * (3 * d) := by simp [haM, Nat.add_mul]
