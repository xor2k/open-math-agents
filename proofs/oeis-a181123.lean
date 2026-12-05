import OMAStatements.S_oeis_a181123
open OMA.S_oeis_a181123

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  constructor
  · exact ⟨49, by decide, 14, 7, by decide, by decide, by decide⟩
  · intro z hz h
    obtain ⟨x, y, hy, hyx, hxy⟩ := h
    have hle : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
    have heq : y ^ 3 + z ^ 3 = x ^ 3 := by omega
    exact fermatLastTheoremThree y z x (by omega) (by omega) (by omega) heq
