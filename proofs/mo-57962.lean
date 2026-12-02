import OMAStatements.S_mo_57962

namespace OMA

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  refine ⟨?_, ?_⟩
  · let β : ℝ := Real.sqrt (a * c / (b * d))
    have hβ_sq : β ^ 2 = a * c / (b * d) := Real.sq_sqrt (by positivity)
    have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
    let l : ℝ := 1 / (2 * (a + β * b))
    have hl : 0 < l := by positivity
    let m : ℝ := l * β * b / c
    have hm : 0 < m := by positivity
    refine ⟨l, m, 1, β, hl, hm, one_pos, hβ, ?_⟩
    have hm_c : m * 1 * c = l * β * b := by
      dsimp [m]
      field_simp
    have hm_d : m * β * d = l * 1 * a := by
      dsimp [m]
      have hbd : b * d ≠ 0 := by positivity
      calc
        l * β * b / c * β * d = l * β ^ 2 * (b * d) / c := by ring
        _ = l * (a * c / (b * d)) * (b * d) / c := by rw [hβ_sq]
        _ = l * 1 * a := by field_simp
    have h1 : l * 1 * a + l * β * b = 1 / 2 := by
      dsimp [l]
      have hpos : a + β * b ≠ 0 := by positivity
      field_simp
    refine ⟨h1, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · intro l m α β hl hm hα hβ hbal
    rcases hbal with ⟨h1, h2, h3, h4⟩
    have hsymm : l * β * b = m * α * c := by linarith
    have hdiag : l * α * a = m * β * d := by linarith
    have hsq : (l * β * b) ^ 2 * (d * a) = (l * α * a) ^ 2 * (b * c) := by
      calc
        (l * β * b) ^ 2 * (d * a) = (l * β * b) * (l * β * b) * (d * a) := by ring
        _ = (l * β * b) * (m * α * c) * (d * a) := by rw [hsymm]
        _ = (l * α * a) * (m * β * d) * (b * c) := by ring
        _ = (l * α * a) * (l * α * a) * (b * c) := by rw [hdiag]
        _ = (l * α * a) ^ 2 * (b * c) := by ring
    have hratio_sq : (l * β * b / (l * α * a)) ^ 2 = b * c / (d * a) := by
      have hla : l * α * a ≠ 0 := by positivity
      have hda : d * a ≠ 0 := by positivity
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hla) hda]
      linear_combination hsq
    have hratio : l * β * b / (l * α * a) = Real.sqrt (b * c / (d * a)) := by
      have hpos : 0 ≤ l * β * b / (l * α * a) := by positivity
      rw [← Real.sqrt_sq hpos, hratio_sq]
    have hsum : l * α * a * (1 + Real.sqrt (b * c / (d * a))) = 1 / 2 := by
      have hla : l * α * a ≠ 0 := by positivity
      rw [← hratio]
      calc
        l * α * a * (1 + l * β * b / (l * α * a)) = l * α * a + l * β * b := by field_simp
        _ = 1 / 2 := h1
    have hleft : l * α * a = 1 / (2 * (1 + Real.sqrt (b * c / (d * a)))) := by
      have hpos : 1 + Real.sqrt (b * c / (d * a)) ≠ 0 := by
        have := Real.sqrt_nonneg (b * c / (d * a))
        linarith
      field_simp at hsum ⊢
      linarith
    exact ⟨hleft, hsymm, hdiag⟩
