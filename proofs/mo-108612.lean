import OMAStatements.S_mo_108612

/-- The bounds `m ≤ 2 φ(m)^2` and `m ≤ φ(m)^2` for odd `m` are adapted from
`totient_bound` in proofs/oeis-a131883.lean. -/
private lemma totient_bound : ∀ m : ℕ,
    m ≤ 2 * Nat.totient m ^ 2 ∧ (Odd m → m ≤ Nat.totient m ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp
      · simp
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | hodd
      · have hm2 : m = 2 * r := by omega
        obtain ⟨ih1, ih2⟩ := ih r (by omega)
        refine ⟨?_, fun ho => ?_⟩
        · rcases Nat.even_or_odd r with he | ho
          · rw [hm2, Nat.totient_two_mul_of_even he]
            nlinarith [ih1]
          · rw [hm2, Nat.totient_two_mul_of_odd ho]
            have h1 := ih2 ho
            nlinarith [h1]
        · obtain ⟨s, hs⟩ := ho
          omega
      · obtain ⟨p, hp⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
        have hpp : p.Prime := by
          rw [hp]
          exact Nat.minFac_prime (by omega)
        obtain ⟨r, hr⟩ : p ∣ m := by
          rw [hp]
          exact Nat.minFac_dvd m
        have hp2 := hpp.two_le
        have hpne : p ≠ 2 := by
          rintro rfl
          obtain ⟨s, hs⟩ := hodd
          omega
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have hq2 : 2 ≤ q := by omega
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · rw [h, mul_zero] at hr
            omega
          · exact h
        have hrodd : Odd r := by
          rw [hr] at hodd
          exact (Nat.odd_mul.1 hodd).2
        have hrlt : r < m := by
          rw [hr]
          exact lt_mul_of_one_lt_left hr0 (by omega)
        have ih2 := (ih r hrlt).2 hrodd
        have hφ : q * Nat.totient r ≤ Nat.totient m := by
          have h1 := Nat.totient_super_multiplicative p r
          rw [Nat.totient_prime hpp, ← hr, hq, Nat.add_sub_cancel] at h1
          exact h1
        have hkey : m ≤ Nat.totient m ^ 2 := by
          calc m = (q + 1) * r := by rw [hr, hq]
            _ ≤ (q + 1) * Nat.totient r ^ 2 := Nat.mul_le_mul_left _ ih2
            _ ≤ q ^ 2 * Nat.totient r ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = (q * Nat.totient r) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ Nat.totient m ^ 2 := Nat.pow_le_pow_left hφ 2
        exact ⟨by omega, fun _ => hkey⟩

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  refine (Finset.range (2 * n ^ 2 + 1)).finite_toSet.subset ?_
  intro m hm
  change Nat.totient m = n at hm
  have h := (totient_bound m).1
  rw [hm] at h
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
