import OMAStatements.S_mo_280175

open OMA.S_mo_280175

namespace Aux280175

lemma s2_bounds : (14142135623730950488016887242 / 10 ^ 28 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2 < 14142135623730950488016887243 / 10 ^ 28 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma s19_bounds : (43588989435406735522369819838 / 10 ^ 28 : ℝ) < Real.sqrt 19 ∧
    Real.sqrt 19 < 43588989435406735522369819839 / 10 ^ 28 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma s11_bounds : (33166247903553998491149327366 / 10 ^ 28 : ℝ) < Real.sqrt 11 ∧
    Real.sqrt 11 < 33166247903553998491149327367 / 10 ^ 28 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma inv_pi_bounds : (1 / 3.14159265358979323847 : ℝ) < 1 / Real.pi ∧
    1 / Real.pi < 1 / 3.14159265358979323846 := by
  constructor
  · exact one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d20
  · exact one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_d20

lemma g190_bounds :
    ((1877581 - 869892 * (14142135623730950488016887243 / 10 ^ 28)) /
        (466578 * (43588989435406735522369819839 / 10 ^ 28)) : ℝ) ≤ G190 ∧
    G190 ≤ (1877581 - 869892 * (14142135623730950488016887242 / 10 ^ 28)) /
        (466578 * (43588989435406735522369819838 / 10 ^ 28)) := by
  obtain ⟨a1, a2⟩ := s2_bounds
  obtain ⟨b1, b2⟩ := s19_bounds
  have hs19 : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  unfold G190
  constructor
  · apply div_le_div₀
    · linarith
    · linarith
    · positivity
    · linarith
  · apply div_le_div₀
    · norm_num
    · linarith
    · norm_num
    · linarith

end Aux280175

open Aux280175 in
theorem OMA.solution : type_of% @OMA.S_mo_280175.main := by
  obtain ⟨p1, p2⟩ := inv_pi_bounds
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := g190_bounds
    have e1 : (528 / 10 ^ 19 : ℝ) < 1 / 3.14159265358979323847 -
        (1877581 - 869892 * (14142135623730950488016887242 / 10 ^ 28)) /
        (466578 * (43588989435406735522369819838 / 10 ^ 28)) := by norm_num
    have e2 : (1 / 3.14159265358979323846 : ℝ) -
        (1877581 - 869892 * (14142135623730950488016887243 / 10 ^ 28)) /
        (466578 * (43588989435406735522369819839 / 10 ^ 28)) < 529 / 10 ^ 19 := by norm_num
    constructor <;> linarith
  · obtain ⟨c1, c2⟩ := s11_bounds
    have hy : G253 = -37515813 / 6523272 + 11937508 / 6523272 * Real.sqrt 11 := by
      unfold G253
      ring
    rw [hy]
    constructor
    · have e1 : (75 / 10 ^ 21 : ℝ) < -37515813 / 6523272 + 11937508 / 6523272 *
          (33166247903553998491149327366 / 10 ^ 28) - 1 / 3.14159265358979323846 := by norm_num
      linarith
    · have e2 : (-37515813 / 6523272 + 11937508 / 6523272 *
          (33166247903553998491149327367 / 10 ^ 28) - 1 / 3.14159265358979323847 : ℝ) < 80 / 10 ^ 21 := by
        norm_num
      linarith
  · obtain ⟨a1, a2⟩ := s2_bounds
    have hz : G58 = 2206 / 9801 * Real.sqrt 2 := by
      unfold G58
      ring
    rw [hz]
    constructor
    · have e1 : (774 / 10 ^ 11 : ℝ) < 1 / 3.14159265358979323847 - 2206 / 9801 *
          (14142135623730950488016887243 / 10 ^ 28) := by norm_num
      linarith
    · have e2 : (1 / 3.14159265358979323846 - 2206 / 9801 *
          (14142135623730950488016887242 / 10 ^ 28) : ℝ) < 775 / 10 ^ 11 := by norm_num
      linarith
