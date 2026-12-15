import OMAStatements.S_mo_122309

open OMA.S_mo_122309

theorem OMA.solution : type_of% @OMA.S_mo_122309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S addR negR zeroR addS negS zeroS η ε hAssocR hZeroR hNegR hS hEpsAdd hEpsNeg hEpsEta
    refine ⟨?_, ?_⟩
    · intro x
      rw [hEpsEta]
    · intro x
      refine ⟨⟨ε x, addR (negR (η (ε x))) x, ?_, ?_⟩, ?_⟩
      · rw [← hAssocR, (hNegR (η (ε x))).1, (hZeroR x).2]
      · rw [hEpsAdd, hEpsNeg, hEpsEta, (hS (ε x)).1]
      · intro s1 s2 k1 k2 hEq hk1 hk2
        have hs : s1 = s2 := by
          have h := congrArg ε hEq
          rw [hEpsAdd, hEpsAdd, hEpsEta, hEpsEta, hk1, hk2, (hS s1).2, (hS s2).2] at h
          exact h
        refine ⟨hs, ?_⟩
        subst s2
        have h := congrArg (addR (negR (η s1))) hEq
        rw [← hAssocR, ← hAssocR, (hNegR (η s1)).2, (hZeroR k1).2, (hZeroR k2).2] at h
        exact h
  · intro R N mul one actL hOneL
    refine ⟨?_, ?_⟩
    · rintro ⟨r0, rs, n⟩
      simp only [barFace, extraDeg, hOneL]
    · intro k ⟨r0, rs, n⟩ hrs
      cases rs with
      | nil => exact absurd rfl hrs
      | cons r1 rest =>
        change barFace mul mul actL (k + 1) (one, r0 :: r1 :: rest, n) =
          extraDeg one (barFace mul mul actL k (r0, r1 :: rest, n))
        cases k with
        | zero =>
          simp only [barFace, List.length_cons, Nat.succ_lt_succ_iff, Nat.zero_lt_succ,
            if_true, listMulAt, extraDeg]
        | succ m =>
          by_cases h : m < rest.length
          · simp only [barFace, List.length_cons, Nat.succ_lt_succ_iff, h, if_true,
              listMulAt, extraDeg]
          · simp only [barFace, List.length_cons, Nat.succ_lt_succ_iff, h, if_false, popLast]
            cases popLast (r1 :: rest) <;> rfl
  · intro R mul one hAssoc hOne
    refine ⟨?_, ?_, ?_⟩
    · intro r
      exact ⟨(hOne r).2, (hOne r).1⟩
    · rintro ⟨a, b, c⟩
      exact ⟨(hAssoc a b c).symm, hAssoc c a b, (hAssoc b c a).symm⟩
    · intro f ⟨a, b, c⟩
      simp only [hhBound12, hhBound1, cycFace1_0, cycFace1_1, cycFace2_0, cycFace2_1, cycFace2_2]
      rw [hAssoc a b c, hAssoc c a b, hAssoc b c a]
      omega
  · intro R mul one hAssoc hOne
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨(hOne one).1, (hOne one).1⟩
    · intro u u' v v' ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      refine ⟨?_, ?_⟩
      · rw [hAssoc, ← hAssoc v v' u', hv1, (hOne u').1, hu1]
      · rw [hAssoc, ← hAssoc u' u v, hu2, (hOne v).1, hv2]
    · intro u v1 v2 ⟨_, hv1⟩ ⟨hv2, _⟩
      calc
        v1 = mul v1 one := ((hOne v1).2).symm
        _ = mul v1 (mul u v2) := by rw [hv2]
        _ = mul (mul v1 u) v2 := (hAssoc v1 u v2).symm
        _ = mul one v2 := by rw [hv1]
        _ = v2 := (hOne v2).1
