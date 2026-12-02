import OMAStatements.S_mo_129263
import Mathlib

open OMA.S_mo_129263

lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    {i : α} (hi : i ∈ s) :
    ((s.powersetCard (k + 1)).filter (fun A => i ∈ A)).card =
      ((s.erase i).powersetCard k).card := by
  refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    rcases hA with ⟨⟨hAs, hAc⟩, hiA⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hAs hx.2⟩
    · rw [Finset.card_erase_of_mem hiA, hAc]
      omega
  · intro A hA B hB hAB
    simp only [Finset.mem_filter] at hA hB
    have h1 : insert i (A.erase i) = A := Finset.insert_erase hA.2
    have h2 : insert i (B.erase i) = B := Finset.insert_erase hB.2
    rw [← h1, ← h2, hAB]
  · intro B hB
    simp only [Finset.mem_powersetCard] at hB
    rcases hB with ⟨hBs, hBc⟩
    have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hBs h)).1 rfl
    refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i B⟩
    · exact Finset.insert_subset_iff.mpr ⟨hi, hBs.trans (Finset.erase_subset i s)⟩
    · rw [Finset.card_insert_of_notMem hiB, hBc]

lemma card_powersetCard_filter_mem₂ {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ((s.powersetCard (k + 2)).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      (((s.erase i).erase j).powersetCard k).card := by
  refine Finset.card_bij (fun A _ => (A.erase i).erase j) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    rcases hA with ⟨⟨hAs, hAc⟩, hiA, hjA⟩
    have hj_erase : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjA⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx.2).1, hAs (Finset.mem_erase.mp hx.2).2⟩⟩
    · rw [Finset.card_erase_of_mem hj_erase, Finset.card_erase_of_mem hiA, hAc]
      omega
  · intro A hA B hB hAB
    simp only [Finset.mem_filter] at hA hB
    have hjA : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
    have hjB : j ∈ B.erase i := Finset.mem_erase.mpr ⟨hij.symm, hB.2.2⟩
    have h1 : insert i (insert j ((A.erase i).erase j)) = A := by
      rw [Finset.insert_erase hjA, Finset.insert_erase hA.2.1]
    have h2 : insert i (insert j ((B.erase i).erase j)) = B := by
      rw [Finset.insert_erase hjB, Finset.insert_erase hB.2.1]
    rw [← h1, ← h2, hAB]
  · intro B hB
    simp only [Finset.mem_powersetCard] at hB
    rcases hB with ⟨hBs, hBc⟩
    have hjB : j ∉ B := fun h => (Finset.mem_erase.mp (hBs h)).1 rfl
    have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBs h)).2).1 rfl
    have hi_ins : i ∉ insert j B := by
      rw [Finset.mem_insert]
      exact fun h => h.elim hij hiB
    refine ⟨insert i (insert j B), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
      · refine Finset.insert_subset_iff.mpr ⟨hi, Finset.insert_subset_iff.mpr ⟨hj, ?_⟩⟩
        exact hBs.trans ((Finset.erase_subset j _).trans (Finset.erase_subset i s))
      · rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjB, hBc]
    · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjB]

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU_card : U.card = 100 := Finset.card_range 100
  have hUi_card : (U.erase i).card = 99 := by
    rw [Finset.card_erase_of_mem hi, hU_card]
  have hj_Ui : j ∈ U.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hUij_card : ((U.erase i).erase j).card = 98 := by
    rw [Finset.card_erase_of_mem hj_Ui, hUi_card]
  have h_c1 : (Nat.choose 100 33 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by decide : 33 ≤ 100)).ne'
  have h_eq1 : 100 * Nat.choose 99 32 = 33 * Nat.choose 100 33 := by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq 99 32
  have h_eq2 : 99 * Nat.choose 98 31 = 32 * Nat.choose 99 32 := by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq 98 31
  have h_eq1_q : (Nat.choose 99 32 : ℚ) = 33 / 100 * (Nat.choose 100 33 : ℚ) := by
    have : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = 33 * (Nat.choose 100 33 : ℚ) := by
      exact_mod_cast h_eq1
    linarith
  have h_eq2_q : (Nat.choose 98 31 : ℚ) = 8 / 75 * (Nat.choose 100 33 : ℚ) := by
    have : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = 32 * (Nat.choose 99 32 : ℚ) := by
      exact_mod_cast h_eq2
    linarith [h_eq1_q]
  constructor
  · unfold prob
    rw [if_pos hi, card_powersetCard_filter_mem U 32 hi]
    rw [Finset.card_powersetCard, Finset.card_powersetCard, hU_card, hUi_card]
    rw [h_eq1_q]
    field_simp
    norm_num
  · unfold prob
    rw [if_pos ⟨hi, hj⟩, card_powersetCard_filter_mem₂ U 31 hi hj hij]
    rw [Finset.card_powersetCard, Finset.card_powersetCard, hU_card, hUij_card]
    rw [h_eq2_q]
    field_simp
    norm_num
