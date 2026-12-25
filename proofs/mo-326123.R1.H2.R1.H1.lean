import OMAReductions.R_mo_326123_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H1: no prime p < 10000 with p % 8 = 1 or 3 is a Wieferich prime.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H1

/-- Binary modular exponentiation computing `b ^ e % m`. -/
private def powMod (b e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := powMod (b * b % m) (e / 2) m
    if e % 2 = 0 then half else (half * b) % m
termination_by e
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem powMod_eq (e : ℕ) : ∀ b m : ℕ, powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro b m
    unfold powMod
    split_ifs with h0 h2
    · subst h0
      simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      rw [← Nat.pow_mod, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

/-- Verify that neither `8 * k + 3` nor (when `k ≠ 0`) `8 * k + 1` satisfies
`2 ^ (p - 1) % (p * p) = 1`. -/
private def checkStep (k : ℕ) : Bool :=
  let p3 := 8 * k + 3
  let ok3 := powMod 2 (p3 - 1) (p3 * p3) != 1
  let ok1 :=
    if k == 0 then true
    else
      let p1 := 8 * k + 1
      powMod 2 (p1 - 1) (p1 * p1) != 1
  ok3 && ok1

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkStep (lo + len) && checkRange lo len

private theorem checkRange_sound (lo : ℕ) :
    ∀ len, checkRange lo len = true → ∀ k, lo ≤ k → k < lo + len → checkStep k = true
  | 0, _, _, h1, h2 => by omega
  | len + 1, h, k, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = lo + len
    · exact hk ▸ h.1
    · exact checkRange_sound lo len h.2 k h1 (by omega)

private theorem checkStep_sound {k p : ℕ} (hstep : checkStep k = true)
    (hp3 : 3 ≤ p) (hdiv : p / 8 = k) (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    powMod 2 (p - 1) (p * p) ≠ 1 := by
  simp only [checkStep, Bool.and_eq_true] at hstep
  rcases hmod with h1 | h3
  · have hk0 : k ≠ 0 := by omega
    have hp1 : p = 8 * k + 1 := by omega
    have hok1 := hstep.2
    simp [hk0] at hok1
    simpa [hp1] using hok1
  · have hp3' : p = 8 * k + 3 := by omega
    have hok3 := hstep.1
    simp at hok3
    simpa [hp3'] using hok3

private theorem chunk_00 : checkRange 0 32 = true := by decide +kernel
private theorem chunk_01 : checkRange 32 32 = true := by decide +kernel
private theorem chunk_02 : checkRange 64 32 = true := by decide +kernel
private theorem chunk_03 : checkRange 96 32 = true := by decide +kernel
private theorem chunk_04 : checkRange 128 32 = true := by decide +kernel
private theorem chunk_05 : checkRange 160 32 = true := by decide +kernel
private theorem chunk_06 : checkRange 192 32 = true := by decide +kernel
private theorem chunk_07 : checkRange 224 32 = true := by decide +kernel
private theorem chunk_08 : checkRange 256 32 = true := by decide +kernel
private theorem chunk_09 : checkRange 288 32 = true := by decide +kernel
private theorem chunk_10 : checkRange 320 32 = true := by decide +kernel
private theorem chunk_11 : checkRange 352 32 = true := by decide +kernel
private theorem chunk_12 : checkRange 384 32 = true := by decide +kernel
private theorem chunk_13 : checkRange 416 32 = true := by decide +kernel
private theorem chunk_14 : checkRange 448 32 = true := by decide +kernel
private theorem chunk_15 : checkRange 480 32 = true := by decide +kernel
private theorem chunk_16 : checkRange 512 32 = true := by decide +kernel
private theorem chunk_17 : checkRange 544 32 = true := by decide +kernel
private theorem chunk_18 : checkRange 576 32 = true := by decide +kernel
private theorem chunk_19 : checkRange 608 32 = true := by decide +kernel
private theorem chunk_20 : checkRange 640 32 = true := by decide +kernel
private theorem chunk_21 : checkRange 672 32 = true := by decide +kernel
private theorem chunk_22 : checkRange 704 32 = true := by decide +kernel
private theorem chunk_23 : checkRange 736 32 = true := by decide +kernel
private theorem chunk_24 : checkRange 768 32 = true := by decide +kernel
private theorem chunk_25 : checkRange 800 32 = true := by decide +kernel
private theorem chunk_26 : checkRange 832 32 = true := by decide +kernel
private theorem chunk_27 : checkRange 864 32 = true := by decide +kernel
private theorem chunk_28 : checkRange 896 32 = true := by decide +kernel
private theorem chunk_29 : checkRange 928 32 = true := by decide +kernel
private theorem chunk_30 : checkRange 960 32 = true := by decide +kernel
private theorem chunk_31 : checkRange 992 32 = true := by decide +kernel
private theorem chunk_32 : checkRange 1024 32 = true := by decide +kernel
private theorem chunk_33 : checkRange 1056 32 = true := by decide +kernel
private theorem chunk_34 : checkRange 1088 32 = true := by decide +kernel
private theorem chunk_35 : checkRange 1120 32 = true := by decide +kernel
private theorem chunk_36 : checkRange 1152 32 = true := by decide +kernel
private theorem chunk_37 : checkRange 1184 32 = true := by decide +kernel
private theorem chunk_38 : checkRange 1216 32 = true := by decide +kernel
private theorem chunk_39 : checkRange 1248 2 = true := by decide +kernel

private theorem checkStep_all (k : ℕ) (hk : k < 1250) : checkStep k = true := by
  if h : k < 32 then exact checkRange_sound 0 32 chunk_00 k (by omega) h
  else if h : k < 64 then exact checkRange_sound 32 32 chunk_01 k (by omega) h
  else if h : k < 96 then exact checkRange_sound 64 32 chunk_02 k (by omega) h
  else if h : k < 128 then exact checkRange_sound 96 32 chunk_03 k (by omega) h
  else if h : k < 160 then exact checkRange_sound 128 32 chunk_04 k (by omega) h
  else if h : k < 192 then exact checkRange_sound 160 32 chunk_05 k (by omega) h
  else if h : k < 224 then exact checkRange_sound 192 32 chunk_06 k (by omega) h
  else if h : k < 256 then exact checkRange_sound 224 32 chunk_07 k (by omega) h
  else if h : k < 288 then exact checkRange_sound 256 32 chunk_08 k (by omega) h
  else if h : k < 320 then exact checkRange_sound 288 32 chunk_09 k (by omega) h
  else if h : k < 352 then exact checkRange_sound 320 32 chunk_10 k (by omega) h
  else if h : k < 384 then exact checkRange_sound 352 32 chunk_11 k (by omega) h
  else if h : k < 416 then exact checkRange_sound 384 32 chunk_12 k (by omega) h
  else if h : k < 448 then exact checkRange_sound 416 32 chunk_13 k (by omega) h
  else if h : k < 480 then exact checkRange_sound 448 32 chunk_14 k (by omega) h
  else if h : k < 512 then exact checkRange_sound 480 32 chunk_15 k (by omega) h
  else if h : k < 544 then exact checkRange_sound 512 32 chunk_16 k (by omega) h
  else if h : k < 576 then exact checkRange_sound 544 32 chunk_17 k (by omega) h
  else if h : k < 608 then exact checkRange_sound 576 32 chunk_18 k (by omega) h
  else if h : k < 640 then exact checkRange_sound 608 32 chunk_19 k (by omega) h
  else if h : k < 672 then exact checkRange_sound 640 32 chunk_20 k (by omega) h
  else if h : k < 704 then exact checkRange_sound 672 32 chunk_21 k (by omega) h
  else if h : k < 736 then exact checkRange_sound 704 32 chunk_22 k (by omega) h
  else if h : k < 768 then exact checkRange_sound 736 32 chunk_23 k (by omega) h
  else if h : k < 800 then exact checkRange_sound 768 32 chunk_24 k (by omega) h
  else if h : k < 832 then exact checkRange_sound 800 32 chunk_25 k (by omega) h
  else if h : k < 864 then exact checkRange_sound 832 32 chunk_26 k (by omega) h
  else if h : k < 896 then exact checkRange_sound 864 32 chunk_27 k (by omega) h
  else if h : k < 928 then exact checkRange_sound 896 32 chunk_28 k (by omega) h
  else if h : k < 960 then exact checkRange_sound 928 32 chunk_29 k (by omega) h
  else if h : k < 992 then exact checkRange_sound 960 32 chunk_30 k (by omega) h
  else if h : k < 1024 then exact checkRange_sound 992 32 chunk_31 k (by omega) h
  else if h : k < 1056 then exact checkRange_sound 1024 32 chunk_32 k (by omega) h
  else if h : k < 1088 then exact checkRange_sound 1056 32 chunk_33 k (by omega) h
  else if h : k < 1120 then exact checkRange_sound 1088 32 chunk_34 k (by omega) h
  else if h : k < 1152 then exact checkRange_sound 1120 32 chunk_35 k (by omega) h
  else if h : k < 1184 then exact checkRange_sound 1152 32 chunk_36 k (by omega) h
  else if h : k < 1216 then exact checkRange_sound 1184 32 chunk_37 k (by omega) h
  else if h : k < 1248 then exact checkRange_sound 1216 32 chunk_38 k (by omega) h
  else exact checkRange_sound 1248 2 chunk_39 k (by omega) (by omega)

end OMA.P_mo_326123_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1.H1 := by
  intro p hp hlt hmod hw
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hk : p / 8 < 1250 := by omega
  have hne : powMod 2 (p - 1) (p * p) ≠ 1 :=
    checkStep_sound (checkStep_all (p / 8) hk) hp3 rfl hmod
  rw [powMod_eq] at hne
  apply hne
  have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := hw
  have heq : 2 ^ (p - 1) = p * p * c + 1 := by
    rw [sq] at hc
    omega
  have hgt : 1 < p * p := by nlinarith
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hgt]
