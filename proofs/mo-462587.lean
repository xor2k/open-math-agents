import OMAStatements.S_mo_462587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  open OMA.S_mo_462587 in
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  open OMA.S_mo_462587 in
  have hX : ∀ i : Bool, (MvPowerSeries.X i : R) ≠ 0 := by
    intro i h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
    simp [MvPowerSeries.coeff_X] at this
  open OMA.S_mo_462587 in
  have ht : t ≠ 0 := mul_ne_zero (hX false) (hX true)
  open OMA.S_mo_462587 in
  have cx : MvPowerSeries.constantCoeff x = 0 := MvPowerSeries.constantCoeff_X _
  open OMA.S_mo_462587 in
  have cy : MvPowerSeries.constantCoeff y = 0 := MvPowerSeries.constantCoeff_X _
  open OMA.S_mo_462587 in
  have ct : MvPowerSeries.constantCoeff t = 0 := by simp [t, cx, cy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    rw [pow_two]
    exact mul_dvd_mul_iff_left ht
  · open OMA.S_mo_462587 in
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩ ⟨g, hg⟩
    have ha : a = x + t * c := by rw [← hc]; ring
    have hb : b = y + t * d := by rw [← hd]; ring
    have h1 : t * (1 + x * d + y * c + t * c * d) = t * (t * g) := by
      rw [← mul_assoc, ← pow_two, ← hg, ha, hb]; simp only [t]; ring
    have h2 := mul_left_cancel₀ ht h1
    have h3 := congrArg MvPowerSeries.constantCoeff h2
    simp [cx, cy, ct] at h3
  · intro A _ e he n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, he, zero_mul]
  · intro A L _ r u hu label special hl n m hn hm
    rw [hl, hl, map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']
