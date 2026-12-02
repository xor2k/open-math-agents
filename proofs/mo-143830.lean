import OMAStatements.S_mo_143830
import Mathlib.NumberTheory.Pell

open Pell

private def pellTwo : Solution₁ 2 := Solution₁.mk 3 2 (by norm_num)

/-- The fundamental solution is `3 + 2√2`, adapted from `f_isFundamental` in
RefactorableNumber.no_three_consecutive_refactorable.lean. -/
private theorem pellTwo_fundamental : IsFundamental pellTwo := by
  refine ⟨by simp [pellTwo], by simp [pellTwo], fun {b} hb => ?_⟩
  have hp := b.prop
  simp only [pellTwo, Solution₁.x_mk]
  by_contra hlt
  have hx : b.x = 2 := by omega
  rw [hx] at hp
  omega

/-- Signed powers of the fundamental solution have even `√2` coefficient. -/
private theorem two_dvd_im_of_norm_one (z : ℤ√2) (hz : z.norm = 1) :
    (2 : ℤ) ∣ z.im := by
  let a : Solution₁ 2 := ⟨z, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hz⟩
  have hpow (n : ℕ) : (2 : ℤ) ∣ (pellTwo ^ n).y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Solution₁.y_mul]
      exact dvd_add (dvd_mul_of_dvd_right (by decide : (2 : ℤ) ∣ pellTwo.y) _)
        (dvd_mul_of_dvd_left ih _)
  have hzpow (n : ℤ) : (2 : ℤ) ∣ (pellTwo ^ n).y := by
    cases n with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
    | negSucc n => simpa only [zpow_negSucc, Solution₁.y_inv, dvd_neg] using hpow (n + 1)
  change (2 : ℤ) ∣ a.y
  obtain ⟨n, hn | hn⟩ := pellTwo_fundamental.eq_zpow_or_neg_zpow a
  · rw [hn]
    exact hzpow n
  · rw [hn, Solution₁.y_neg, dvd_neg]
    exact hzpow n

private def evenCoefficient : Subring (ℤ√2) where
  carrier := {z | (2 : ℤ) ∣ z.im}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb := by
    exact dvd_add ha hb
  neg_mem' ha := by
    exact dvd_neg.mpr ha
  mul_mem' {a b} ha hb := by
    exact dvd_add (dvd_mul_of_dvd_right hb a.re) (dvd_mul_of_dvd_left ha b.re)

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · intro h
    have hle : Subring.closure {z : ℤ√2 | z.norm = 1} ≤ evenCoefficient :=
      Subring.closure_le.mpr two_dvd_im_of_norm_one
    rw [h] at hle
    have hm := hle (Subring.mem_top (x := (Zsqrtd.sqrtd : ℤ√2)))
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hm
  · let S := Subring.closure {z : ℤ√3 | z.norm = 1}
    change S = ⊤
    have hunit : (Zsqrtd.sqrtd + 2 : ℤ√3) ∈ S :=
      Subring.subset_closure (by decide : (Zsqrtd.sqrtd + 2 : ℤ√3).norm = 1)
    have hsqrt : (Zsqrtd.sqrtd : ℤ√3) ∈ S := by
      simpa only [Int.cast_ofNat, add_sub_cancel_right] using
        S.sub_mem hunit (intCast_mem S (2 : ℤ))
    apply top_unique
    rintro ⟨a, b⟩ _
    rw [Zsqrtd.decompose]
    exact S.add_mem (intCast_mem S a) (S.mul_mem hsqrt (intCast_mem S b))
