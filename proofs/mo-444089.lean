import OMAStatements.S_mo_444089

/-- An enumeration of the whole field would force the squaring map to be surjective,
since translating the right-hand sides by a fixed element still covers the field. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444089.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hpC, hp4⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (max C 2) (by decide)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hchar : max C 2 < ringChar (ZMod p) := by
    simpa only [ZMod.ringChar_zmod_n] using hpC
  have hroot : ∃ j : ZMod p, j ^ 2 = -1 := by
    have hmod : p % 4 = 1 := hp4
    obtain ⟨j, hj⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by rw [hmod]; decide)
    exact ⟨j, by simpa only [pow_two] using hj.symm⟩
  let a := ZMod.finEquiv p
  obtain ⟨y₀, y, hy⟩ :=
    hC (ZMod p) (lt_of_le_of_lt (le_max_left C 2) hchar) hroot p a a.injective
  have hsurj : Function.Surjective (fun z : ZMod p ↦ z ^ 2) := by
    intro z
    obtain ⟨i, hi⟩ := a.surjective (z - y₀ ^ 2)
    exact ⟨y i, sub_left_inj.mp ((hy i).trans hi)⟩
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hneg : (-1 : ZMod p) = 1 := hinj (by simp)
  have htwo : ringChar (ZMod p) = 2 := neg_one_eq_one_iff.mp hneg
  exact (not_lt_of_ge (le_max_right C 2)) (htwo ▸ hchar)
