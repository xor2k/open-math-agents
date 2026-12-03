import OMAStatements.S_mo_231933
import Mathlib

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mo_231933.charge]
    norm_num
  · intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hmul_ge : (6 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    have hmul_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have hmul_next_pos : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_231933.charge]
      have hdiv : 6 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one hmul_pos]
        exact hmul_ge
      linarith
    · simp only [OMA.S_mo_231933.charge, Nat.cast_add, Nat.cast_one]
      have hlt : (m : ℝ) * ((m : ℝ) + 1) < ((m : ℝ) + 1) * (((m : ℝ) + 1) + 1) := by nlinarith
      have hdiv : 6 / (((m : ℝ) + 1) * (((m : ℝ) + 1) + 1)) < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        exact div_lt_div_of_pos_left (by norm_num) hmul_pos hlt
      linarith
    · simp only [OMA.S_mo_231933.charge]
      have hdiv : 0 < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
      linarith
  · have h_nat : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h_add : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      h_nat.atTop_add tendsto_const_nhds
    have h_mul : Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
      h_nat.atTop_mul_atTop₀ h_add
    have h_div : Filter.Tendsto (fun m : ℕ => 6 / ((m : ℝ) * ((m : ℝ) + 1))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_mul
    have h_sub : Filter.Tendsto (fun m : ℕ => 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_div
    have h_eq : OMA.S_mo_231933.charge = fun m : ℕ => 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1)) := rfl
    rw [h_eq]
    simpa using h_sub
