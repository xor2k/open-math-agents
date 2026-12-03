import OMAStatements.S_mo_286515
import Mathlib

open OMA.S_mo_286515

private lemma continuous_F (k : ℕ) : Continuous (F k) := by
  unfold F
  fun_prop

private lemma continuous_G (k : ℕ) : Continuous (G k) := by
  unfold G
  fun_prop

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} (hf : Continuous f)
    (h1 : f 1 < 0) (h2 : 0 < f 2) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf.continuousOn hmem
  refine ⟨x, ?_, ?_, hx_eq⟩
  · refine lt_of_le_of_ne hx_mem.1 ?_
    rintro rfl
    linarith
  · refine lt_of_le_of_ne hx_mem.2 ?_
    rintro rfl
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · apply exists_root_Ioo_of_neg_pos (continuous_F k)
    · simp [F]
    · simp [F]
      ring_nf
      norm_num
  · apply exists_root_Ioo_of_neg_pos (continuous_G k)
    · simp [G]
    · simp [G]
      have h : (2 : ℝ) ^ (k + 4) - 2 * (2 : ℝ) ^ (k + 3) + (2 : ℝ) ^ (k + 2) =
          (2 : ℝ) ^ (k + 2) := by ring
      rw [h]
      exact one_lt_pow₀ (by norm_num) (by omega)
