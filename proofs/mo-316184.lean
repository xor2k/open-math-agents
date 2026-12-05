import OMAStatements.S_mo_316184

open OMA.S_mo_316184

universe u

private theorem digit_bounds (s : SignExpansion.{u}) (i : Ordinal.{u}) :
    -1 ≤ digit s i ∧ digit s i ≤ 1 := by
  unfold digit
  split
  · split <;> decide
  · decide

private theorem eq_zeroExpansion {s : SignExpansion.{u}} (hs : s.length = 0) :
    s = zeroExpansion := by
  rcases s with ⟨len, signs⟩
  change len = 0 at hs
  subst len
  unfold zeroExpansion
  congr
  funext i
  have : False := by simpa using i.property
  exact this.elim

private theorem not_signLT_of_prefix {s t : SignExpansion.{u}} {k : Ordinal.{u}}
    (hle : ∀ i ≤ k, digit t i ≤ digit s i) (hne : digit s k ≠ digit t k) :
    ¬ SignLT s t := by
  rintro ⟨i, hagree, hlt⟩
  rcases le_or_gt i k with hik | hki
  · exact (not_lt_of_ge (hle i hik)) hlt
  · exact hne (hagree k hki)

theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hheight hold _
  refine ⟨?_, fun h => (lt_irrefl height) (hold _ h), ?_⟩
  · intro a ha
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      simp [digit, ordinalExpansion, hj, hj.trans ha]
    · simp [digit, ordinalExpansion, ha]
  · let lo : SignExpansion := ⟨height, fun i => decide (i.val ≠ 0)⟩
    let hi : SignExpansion := ⟨height, fun i => decide (i.val = 0)⟩
    have dlo (i : Ordinal) (hi' : i < height) :
        digit lo i = if i = 0 then -1 else 1 := by
      simp only [digit, lo, dif_pos hi']
      by_cases h : i = 0 <;> simp [h]
    have dhi (i : Ordinal) (hi' : i < height) :
        digit hi i = if i = 0 then 1 else -1 := by
      simp only [digit, hi, dif_pos hi']
      by_cases h : i = 0 <;> simp [h]
    have hbelow : SignLT lo zeroExpansion := by
      refine ⟨0, by simp, ?_⟩
      rw [dlo 0 hheight]
      simp [digit, zeroExpansion]
    have habove : SignLT zeroExpansion hi := by
      refine ⟨0, by simp, ?_⟩
      rw [dhi 0 hheight]
      simp [digit, zeroExpansion]
    refine ⟨lo, hi, fun h => (lt_irrefl height) (hold _ h),
      fun h => (lt_irrefl height) (hold _ h), hbelow, habove, ?_⟩
    intro s hs
    refine ⟨?_, fun h => h ▸ ⟨hbelow, habove⟩⟩
    rintro ⟨hlos, hshi⟩
    by_cases hzero : s.length = 0
    · exact eq_zeroExpansion hzero
    · have hpos : 0 < s.length := pos_iff_ne_zero.mpr hzero
      have hlen : s.length < height := hold s hs
      have hend : digit s s.length = 0 := by simp [digit]
      -- The endpoint with the same first sign has extremal digits up to and including `s.length`.
      cases hsign : s.signs ⟨0, hpos⟩
      · exfalso
        apply not_signLT_of_prefix (k := s.length) ?_ ?_ hlos
        · intro i hi'
          by_cases h : i = 0
          · subst i
            rw [dlo 0 hheight]
            simp [digit, hpos, hsign]
          · rw [dlo i (hi'.trans_lt hlen), if_neg h]
            exact (digit_bounds s i).2
        · simp [dlo s.length hlen, hzero, hend]
      · exfalso
        apply not_signLT_of_prefix (k := s.length) ?_ ?_ hshi
        · intro i hi'
          by_cases h : i = 0
          · subst i
            rw [dhi 0 hheight]
            simp [digit, hpos, hsign]
          · rw [dhi i (hi'.trans_lt hlen), if_neg h]
            exact (digit_bounds s i).1
        · simp [dhi s.length hlen, hzero, hend]
