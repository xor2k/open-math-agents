import OMAStatements.S_arxiv_2208_05630
open OMA.S_arxiv_2208_05630

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  classical
  intro n hn
  let : NeZero n := ⟨by omega⟩
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro step _
  let a := step.val + 1
  change Nat.card (ZMod n ⧸ AddSubgroup.zmultiples (a : ZMod n)) = Nat.gcd a n
  let H := AddSubgroup.zmultiples (a : ZMod n)
  have hc : Nat.card (ZMod n ⧸ H) * Nat.card H = Nat.card (ZMod n) := by
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm
  have hs : Nat.card H = addOrderOf (a : ZMod n) := by
    exact Nat.card_zmultiples _
  have ho : addOrderOf (a : ZMod n) = n / Nat.gcd a n := by
    let d := Nat.gcd a n
    let b := a / d
    let m := n / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
    have ha : b * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a n)
    have hnd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right a n)
    have hcop : Nat.Coprime b m := Nat.coprime_div_gcd_div_gcd hd
    have aux (k : ℕ) : addOrderOf (a : ZMod n) ∣ k ↔ m ∣ k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff]
      have hmul : k * a = (k * b) * d := by rw [mul_assoc, ha]
      rw [hmul]
      constructor
      · rintro ⟨l, hl⟩
        rw [← hnd, mul_right_comm m d l] at hl
        have hdiv : m ∣ k * b := ⟨l, mul_right_cancel₀ hd.ne' hl⟩
        exact hcop.symm.dvd_of_dvd_mul_right hdiv
      · rintro ⟨l, rfl⟩
        exact ⟨l * b, by rw [← hnd]; ac_rfl⟩
    exact Nat.dvd_antisymm ((aux m).mpr (dvd_refl _)) ((aux _).mp (dvd_refl _))
  have hz : Nat.card (ZMod n) = n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hs, ho, hz] at hc
  have hm : Nat.gcd a n * (n / Nat.gcd a n) = n := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a n)]
  have hd : n / Nat.gcd a n ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hm
    omega
  exact mul_right_cancel₀ hd (hc.trans hm.symm)
