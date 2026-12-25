import OMAStatements.S_mo_71008
import Mathlib

namespace OMA.P_mo_71008

open OMA.S_mo_71008

lemma bernQ_0 : bernQ 0 = 1 := by simp [bernQ]
lemma bernQ_1 : bernQ 1 = -1 / 2 := by
  rw [bernQ, Fin.sum_univ_one]; simp only [Fin.val_zero, bernQ_0]; norm_num [Nat.choose]
lemma bernQ_2 : bernQ 2 = 1 / 6 := by
  rw [bernQ, Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, bernQ_0, bernQ_1]
  norm_num [Nat.choose]
lemma bernQ_3 : bernQ 3 = 0 := by
  rw [bernQ, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, bernQ_0, bernQ_1, bernQ_2]
  norm_num [Nat.choose]
lemma bernQ_4 : bernQ 4 = -1 / 30 := by
  rw [bernQ, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, bernQ_0, bernQ_1, bernQ_2, bernQ_3,
    show (3 : Fin 4).val = 3 from rfl]
  norm_num [Nat.choose]
lemma bernQ_5 : bernQ 5 = 0 := by
  rw [bernQ, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  norm_num [Nat.choose]
lemma bernQ_6 : bernQ 6 = 1 / 42 := by
  rw [bernQ, Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4,
    bernQ_5, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl]
  norm_num [Nat.choose]
lemma bernQ_7 : bernQ 7 = 0 := by
  rw [bernQ, Fin.sum_univ_seven]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4,
    bernQ_5, bernQ_6, show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]
  norm_num [Nat.choose]
lemma bernQ_8 : bernQ 8 = -1 / 30 := by
  rw [bernQ, Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4,
    bernQ_5, bernQ_6, bernQ_7, show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [Nat.choose]
lemma bernQ_9 : bernQ 9 = 0 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4, bernQ_5, bernQ_6, bernQ_7, bernQ_8, Nat.choose]
lemma bernQ_10 : bernQ 10 = 5 / 66 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4, bernQ_5, bernQ_6, bernQ_7, bernQ_8, bernQ_9, Nat.choose]
lemma bernQ_11 : bernQ 11 = 0 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4, bernQ_5, bernQ_6, bernQ_7, bernQ_8, bernQ_9, bernQ_10, Nat.choose]
lemma bernQ_12 : bernQ 12 = -691 / 2730 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [bernQ_0, bernQ_1, bernQ_2, bernQ_3, bernQ_4, bernQ_5, bernQ_6, bernQ_7, bernQ_8, bernQ_9, bernQ_10, bernQ_11, Nat.choose]

end OMA.P_mo_71008

open OMA.P_mo_71008 OMA.S_mo_71008 in
theorem OMA.solution : type_of% @OMA.S_mo_71008.main := by
  intro m k p
  have h1 : imJOrder 1 = 24 := by unfold imJOrder; norm_num [bernQ_2]
  have h2 : imJOrder 2 = 240 := by unfold imJOrder; norm_num [bernQ_4]
  have h3 : imJOrder 3 = 504 := by unfold imJOrder; norm_num [bernQ_6]
  have h4 : imJOrder 4 = 480 := by unfold imJOrder; norm_num [bernQ_8]
  have h5 : imJOrder 5 = 264 := by unfold imJOrder; norm_num [bernQ_10]
  have h6 : imJOrder 6 = 65520 := by unfold imJOrder; norm_num [bernQ_12]
  refine ⟨?_, ?_, ⟨rfl, rfl⟩,
    ⟨bernQ_2, bernQ_4, bernQ_6, bernQ_8, bernQ_10, bernQ_12⟩,
    ⟨h1, h2, h3, h4, h5, h6⟩, ?_, ?_, ⟨rfl, rfl, by decide⟩, ?_⟩
  · unfold bottPiSO; simp [Nat.add_mod_right]
  · intro hk
    unfold bottPiSO
    have hmod : (4 * k - 1) % 8 = 3 ∨ (4 * k - 1) % 8 = 7 := by omega
    rcases hmod with h | h <;> simp [h]
  · rw [h4, h5]; norm_num
  · refine ⟨by rw [h4]; norm_num, by rw [h5]; norm_num, by rw [bernQ_12]; norm_num⟩
  · intro hk hp hp3 hp13
    have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have : p ∈ Finset.Icc 3 13 := Finset.mem_Icc.mpr ⟨hp3, hp13⟩
      interval_cases p
      · exact Or.inl rfl
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      have := Finset.mem_Icc.mp hk; omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [h1, h2, h3, h4, h5, h6] <;> decide
