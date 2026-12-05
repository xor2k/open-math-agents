import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1
import Mathlib

/-! A greedy selection of marks with distinct coordinates and slopes. -/

open OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1.H2 := by
  classical
  unfold H2
  intro T X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hXT hX
    rcases X.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨∅, by simp⟩
    · obtain ⟨hw0, h0, h1, h2⟩ := hX w hw
      let B := X.filter (fun q =>
        q 0 = w 0 ∨ q 1 = w 1 ∨ q 1 / q 0 = w 1 / w 0)
      let C₀ := T.filter (fun q => q 0 = w 0)
      let C₁ := T.filter (fun q => q 1 = w 1)
      let C₂ := T.filter (fun q => q 1 * w 0 = q 0 * w 1)
      have hBX : B ⊆ X := Finset.filter_subset _ _
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hw, Or.inl rfl⟩
      have hCover : B ⊆ (C₀ ∪ C₁) ∪ C₂ := by
        intro q hq
        simp only [B, Finset.mem_filter] at hq
        simp only [Finset.mem_union, C₀, C₁, C₂, Finset.mem_filter]
        have hqT := hXT hq.1
        rcases hq.2 with he | he | he
        · exact Or.inl (Or.inl ⟨hqT, he⟩)
        · exact Or.inl (Or.inr ⟨hqT, he⟩)
        · have hq0 := (hX q hq.1).1
          refine Or.inr ⟨hqT, ?_⟩
          calc
            q 1 * w 0 = w 1 * q 0 := (div_eq_div_iff hq0 hw0).mp he
            _ = q 0 * w 1 := mul_comm _ _
      have hBcard : B.card ≤ 10 := by
        have hc₀ : C₀.card ≤ 3 := h0
        have hc₁ : C₁.card ≤ 3 := h1
        have hc₂ : C₂.card ≤ 4 := h2
        have hCoverCard := Finset.card_le_card hCover
        have hUnion₀₁ := Finset.card_union_le C₀ C₁
        have hUnion := Finset.card_union_le (C₀ ∪ C₁) C₂
        omega
      have hRem : X \ B ⊆ X := Finset.sdiff_subset
      obtain ⟨P, hP, hCard, hP₀, hP₁, hP₂⟩ :=
        ih (X \ B) (Finset.sdiff_ssubset hBX ⟨w, hwB⟩)
          (hRem.trans hXT) (fun q hq => hX q (hRem hq))
      have hPX : P ⊆ X := hP.trans hRem
      have hAvoid {q} (hq : q ∈ P)
          (he : q 0 = w 0 ∨ q 1 = w 1 ∨ q 1 / q 0 = w 1 / w 0) : False := by
        have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hPX hq, he⟩
        exact (Finset.mem_sdiff.mp (hP hq)).2 hqB
      have hwP : w ∉ P := fun h => hAvoid h (Or.inl rfl)
      have hwPSet : w ∉ (P : Set _) := hwP
      refine ⟨insert w P, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hw
        · exact hPX hq
      · rw [Finset.card_insert_of_notMem hwP]
        have hSplit := Finset.card_sdiff_add_card_eq_card hBX
        omega
      · rw [Finset.coe_insert, Set.injOn_insert hwPSet]
        refine ⟨hP₀, ?_⟩
        rintro ⟨q, hq, he⟩
        exact hAvoid hq (Or.inl he)
      · rw [Finset.coe_insert, Set.injOn_insert hwPSet]
        refine ⟨hP₁, ?_⟩
        rintro ⟨q, hq, he⟩
        exact hAvoid hq (Or.inr (Or.inl he))
      · rw [Finset.coe_insert, Set.injOn_insert hwPSet]
        refine ⟨hP₂, ?_⟩
        rintro ⟨q, hq, he⟩
        exact hAvoid hq (Or.inr (Or.inr he))
