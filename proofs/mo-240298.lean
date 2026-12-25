import OMAStatements.S_mo_240298

open OMA.S_mo_240298

theorem OMA.solution : type_of% @OMA.S_mo_240298.main := by
  intro mPos mNeg k q hsum
  refine ⟨?_, ?_, ?_⟩
  · intro h21
    have hk : k = 0 := by omega
    have hm : mNeg = 1 := by omega
    refine ⟨hk, hm, ?_⟩
    rw [hm]
    norm_num
  · intro hk hdet
    have heven_neg : Even mNeg := by
      by_contra hodd
      have ho : Odd mNeg := Nat.not_even_iff_odd.mp hodd
      rw [Odd.neg_one_pow ho] at hdet
      omega
    rcases heven_neg with ⟨t, ht⟩
    have heven_pos : Even mPos := ⟨11 - t, by omega⟩
    have hne : mPos ≠ 21 := by omega
    exact ⟨heven_pos, hne⟩
  · refine ⟨by ring, by ring, ?_⟩
    ring
