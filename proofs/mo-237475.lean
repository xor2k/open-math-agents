import OMAStatements.S_mo_237475

open OMA.S_mo_237475

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro q a b
    funext i
    fin_cases i <;> simp [bracket, smul_eq_mul] <;> ring
  · intro a b
    funext i
    fin_cases i <;> simp [bracket]
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket]
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ?_⟩
    intro h
    have h₂ : (1 : ℚ) * 1 - 0 * 0 = 0 := congrFun h (2 : Fin 6)
    norm_num at h₂
  · intro a b c
    simp [pairing]
    ring
  · intro q a b
    simp [pairing, smul_eq_mul]
    ring
  · intro a b
    unfold pairing
    ring
  · intro a b c
    simp [pairing, bracket]
    ring
  · intro a b ha hb
    simp [Left, bracket, ha.2.2, hb.2.2]
  · intro a b ha hb
    simp [Right, bracket, ha.1, ha.2.1, hb.1, hb.2.1]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5],
      by simp [Left], by simp [Right], ?_⟩
    funext i
    fin_cases i <;> simp
  · rintro a ⟨⟨ha₃, ha₄, ha₅⟩, ⟨ha₀, ha₁, ha₂⟩⟩
    funext i
    fin_cases i <;> assumption
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairing] using h ![1, 0, 0, 0, 0, 0] (by simp [Left])
      · simpa [pairing] using h ![0, 1, 0, 0, 0, 0] (by simp [Left])
      · simpa [pairing] using h ![0, 0, 1, 0, 0, 0] (by simp [Left])
    · rintro ⟨ha₃, ha₄, ha₅⟩ b ⟨hb₃, hb₄, hb₅⟩
      simp [pairing, ha₃, ha₄, ha₅, hb₃, hb₄, hb₅]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairing] using h ![0, 0, 0, 1, 0, 0] (by simp [Right])
      · simpa [pairing] using h ![0, 0, 0, 0, 1, 0] (by simp [Right])
      · simpa [pairing] using h ![0, 0, 0, 0, 0, 1] (by simp [Right])
    · rintro ⟨ha₀, ha₁, ha₂⟩ b ⟨hb₀, hb₁, hb₂⟩
      simp [pairing, ha₀, ha₁, ha₂, hb₀, hb₁, hb₂]
