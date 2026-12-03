import OMAStatements.S_mo_318806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if s < 1 ∧ 1 ≤ t then (1/2 : ℝ) else if i = j then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp only
    split_ifs <;> norm_num
  · intro s t _ i
    dsimp only
    split_ifs <;> cases i <;> simp <;> norm_num
  · intro t i j
    dsimp only
    have : ¬ (t < 1 ∧ 1 ≤ t) := by intro h; linarith [h.1, h.2]
    simp [this]
  · intro s u t hsu hut i j
    dsimp only
    by_cases h1 : s < 1 ∧ 1 ≤ t
    · by_cases h2 : s < 1 ∧ 1 ≤ u
      · have h3 : ¬ (u < 1 ∧ 1 ≤ t) := by intro h; linarith [h.1, h2.2]
        simp only [h1, h2, h3, if_true, if_false]
        cases i <;> cases j <;> simp <;> norm_num
      · have h3 : u < 1 ∧ 1 ≤ t := ⟨by by_contra hh; exact h2 ⟨h1.1, by linarith⟩, h1.2⟩
        simp only [h1, h2, h3, if_true, if_false]
        cases i <;> cases j <;> simp <;> norm_num
    · by_cases h2 : s < 1 ∧ 1 ≤ u
      · exfalso; exact h1 ⟨h2.1, by linarith [h2.2]⟩
      · by_cases h3 : u < 1 ∧ 1 ≤ t
        · exfalso; exact h1 ⟨by linarith [h3.1], h3.2⟩
        · simp only [h1, h2, h3, if_false]
          cases i <;> cases j <;> simp
  · intro hc
    have h := hc.tendsto
    have h0 : (fun t : ℝ => if (0:ℝ) < 1 ∧ 1 ≤ t then (1/2 : ℝ) else if false = true then 1 else 0)
        = fun t => if 1 ≤ t then (1/2:ℝ) else 0 := by
      funext t; simp
    simp only at h
    rw [h0] at h
    have hl : Filter.Tendsto (fun t : ℝ => if 1 ≤ t then (1/2:ℝ) else 0) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : ¬ (1 ≤ t) := not_le.mpr ht
      simp [this]
    have hr := h.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have := tendsto_nhds_unique hr hl
    simp at this
