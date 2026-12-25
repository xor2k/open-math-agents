import OMAStatements.S_mo_384558

/-!
Source: https://mathoverflow.net/questions/384558
Credit: @Kay0k1

Weight-one stalk obstruction under the identification with geometric units. Over an infinite algebraically closed field the stalk has infinitely many elements and every positive power map is onto. In particular no finite-valued stratification can contain this stalk. The motivic identification is an input and higher cohomology is outside scope.
-/

open OMA.S_mo_384558

theorem OMA.solution : type_of% @OMA.S_mo_384558.main := by
  intro K S _ _ _ e
  constructor
  · by_contra h
    haveI : Finite S := not_infinite_iff_finite.mp h
    have hf := (Set.finite_range (fun s : S => (e s : K))).insert 0
    apply Set.infinite_univ (α := K)
    apply hf.subset
    intro x _
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨e.symm (Units.mk0 x hx), by simp⟩
  · intro n hn s
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (e s : K) (Nat.pos_of_ne_zero hn)
    have h : x ≠ 0 := by
      intro h0
      rw [h0,zero_pow hn] at hx
      exact (e s).ne_zero hx.symm
    refine ⟨e.symm (Units.mk0 x h), ?_⟩
    rw [e.apply_symm_apply]
    apply Units.ext
    simpa using hx
