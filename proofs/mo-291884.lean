import OMAStatements.S_mo_291884

open OMA.S_mo_291884

theorem OMA.solution : type_of% @OMA.S_mo_291884.main := by
  intro k A n m d r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold maassCoeff
    have hgcd : Nat.gcd n (Nat.gcd r.natAbs m) = Nat.gcd m (Nat.gcd r.natAbs n) := by
      rw [Nat.gcd_left_comm, Nat.gcd_comm n m, Nat.gcd_left_comm]
    rw [hgcd]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply congrArg A
    have hmul : 4 * (n : ℤ) * (m : ℤ) - r ^ 2 = 4 * (m : ℤ) * (n : ℤ) - r ^ 2 := by ring
    rw [hmul]
  · unfold maassCoeff
    simp only [Int.natAbs_neg, neg_sq]
  · intro h1
    simp [maassCoeff, h1]
  · intro hn hr hm
    have hdn : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hn
    have hdm : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hm
    have hdr : (d : ℤ) ∣ r := Int.natCast_dvd.mpr hr
    rcases hdn with ⟨n', hn'⟩
    rcases hdm with ⟨m', hm'⟩
    rcases hdr with ⟨r', hr'⟩
    have hdisc : 4 * (n : ℤ) * (m : ℤ) - r ^ 2 = (d : ℤ) ^ 2 * (4 * n' * m' - r' ^ 2) := by
      rw [hn', hm', hr']
      ring
    refine ⟨⟨4 * n' * m' - r' ^ 2, hdisc⟩, ?_⟩
    by_cases hd : d = 0
    · subst hd
      simp
    · have hdZ : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      have hd2Z : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hdZ
      rw [hdisc, Int.mul_ediv_cancel_left _ hd2Z, hr', Int.mul_ediv_cancel_left _ hdZ]
      have hre : 4 * n' * m' - r' ^ 2 = -(r' ^ 2) + 4 * (n' * m') := by ring
      rw [hre, Int.add_mul_emod_self_left]
