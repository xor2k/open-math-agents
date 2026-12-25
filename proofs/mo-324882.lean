import OMAStatements.S_mo_324882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324882.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ u c₄' Δ' hu hΔ'
    rw [mul_pow, ← pow_mul]
    norm_num
    field_simp [hu, hΔ']
  · intro p u Δ Δ' hp hu hΔ' hΔ
    let : Fact p.Prime := ⟨hp⟩
    have hpow : padicValInt p (u ^ 12) = 12 * padicValInt p u := by
      change padicValNat p (u ^ 12).natAbs = 12 * padicValNat p u.natAbs
      rw [Int.natAbs_pow, padicValNat.pow u.natAbs 12]
    have hval : padicValInt p Δ = 12 * padicValInt p u + padicValInt p Δ' := by
      rw [hΔ, padicValInt.mul (pow_ne_zero 12 hu) hΔ', hpow]
    refine ⟨hval, fun hlt hdvd ↦ ?_⟩
    have h1 : 1 ≤ padicValInt p u := by
      change 1 ≤ padicValNat p u.natAbs
      have hd_nat : p ^ 1 ∣ u.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hu)).mp hd_nat
    omega
  · intro c₄ Δ u c₄' Δ' hgcd hc₄ hΔ
    have hd1 : u ∣ c₄ := ⟨u ^ 3 * c₄', by rw [hc₄]; ring⟩
    have hd2 : u ∣ Δ := ⟨u ^ 11 * Δ', by rw [hΔ]; ring⟩
    have hd_nat : u.natAbs ∣ Int.gcd c₄ Δ :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd1) (Int.natAbs_dvd_natAbs.mpr hd2)
    rw [hgcd] at hd_nat
    have hu1 : u.natAbs = 1 := Nat.eq_one_of_dvd_one hd_nat
    exact Int.natAbs_eq_iff.mp hu1
