import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1
import Mathlib

/-!
# Normality under integer translation and digit complementation
-/

open NormalNumber

-- adapted from `WallAffine.add_int` in proofs/AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.lean
private theorem normal_add_int {b : ℕ} {x : ℝ} (m : ℤ) (hx : IsNormalInBase b x) :
    IsNormalInBase b (x + (m : ℝ)) := by
  have hd : digitSeq b (x + (m : ℝ)) = digitSeq b x := by
    funext i
    simp only [digitSeq, Int.fract_add_intCast]
  intro k w hw
  simpa only [hd] using hx k w hw

private theorem digitSeq_reflect_add {b : ℕ} (hb : 0 < b) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hyirr : Irrational y) (n : ℕ) :
    digitSeq b (1 - y) n + digitSeq b y n = b - 1 := by
  let p : ℤ := (b : ℤ) ^ (n + 1)
  let u : ℝ := (p : ℝ) * y
  let v : ℝ := (p : ℝ) * (1 - y)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have huirr : Irrational u := hyirr.intCast_mul hp0.ne'
  have hul : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (huirr.ne_int _).symm
  have huv : v = (p : ℝ) - u := by dsimp [u, v]; ring
  -- The scaled irrational argument lies strictly between consecutive integers.
  have hfloor : ⌊v⌋ = p - 1 - ⌊u⌋ := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [huv]
    constructor
    · linarith [Int.lt_floor_add_one u]
    · linarith
  have hp : p ≡ (b : ℤ) [ZMOD (b : ℤ)] := by
    have hz : p ≡ 0 [ZMOD (b : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_pow_self (b : ℤ) (by omega))
    exact hz.trans (by simp [Int.ModEq])
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  have hr0 := Int.emod_nonneg ⌊u⌋ hb'.ne'
  have hrb := Int.emod_lt_of_pos ⌊u⌋ hb'
  have hmod := (hp.sub (Int.ModEq.refl 1)).sub (Int.mod_modEq ⌊u⌋ (b : ℤ)).symm
  change (p - 1 - ⌊u⌋) % (b : ℤ) = ((b : ℤ) - 1 - ⌊u⌋ % (b : ℤ)) % (b : ℤ) at hmod
  have hrem : ((b : ℤ) - 1 - ⌊u⌋ % (b : ℤ)) % (b : ℤ) = (b : ℤ) - 1 - ⌊u⌋ % (b : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hrem] at hmod
  have hdigit (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
      (digitSeq b z n : ℤ) = ⌊(p : ℝ) * z⌋ % (b : ℤ) := by
    rw [digitSeq, Int.fract_eq_self.mpr ⟨hz0, hz1⟩, Int.natCast_emod,
      Int.natCast_floor_eq_floor (mul_nonneg (by positivity) hz0)]
    simp [p]
  have hsum : (digitSeq b (1 - y) n : ℤ) + (digitSeq b y n : ℤ) = (b : ℤ) - 1 := by
    rw [hdigit (1 - y) (by linarith) (by linarith), hdigit y hy0.le hy1]
    change ⌊v⌋ % (b : ℤ) + ⌊u⌋ % (b : ℤ) = (b : ℤ) - 1
    rw [hfloor, hmod]
    omega
  omega

private theorem normal_of_reflect {b : ℕ} (hb : 0 < b) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hyirr : Irrational y)
    (h : IsNormalInBase b (1 - y)) : IsNormalInBase b y := by
  classical
  intro k w hw
  let w' : Fin k → ℕ := fun j => b - 1 - w j
  have hw' (j : Fin k) : w' j < b := by dsimp [w']; omega
  have hmatch (i : ℕ) :
      (∀ j : Fin k, digitSeq b (1 - y) (i + j) = w' j) ↔
      (∀ j : Fin k, digitSeq b y (i + j) = w j) := by
    constructor <;> intro hm j <;> specialize hm j <;> dsimp [w'] at * <;>
      have hd := digitSeq_reflect_add hb hy0 hy1 hyirr (i + j) <;>
      have hj := hw j <;> omega
  simpa only [hmatch] using h k w' hw'

theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h x hx hxirr b hb hbase
  let y := Int.fract x
  have hyint : IsIntegral ℤ y := hx.sub (isIntegral_intCast ⌊x⌋)
  have hyirr : Irrational y := hxirr.sub_intCast ⌊x⌋
  have hy0 : 0 < y := lt_of_le_of_ne (Int.fract_nonneg x) hyirr.ne_zero.symm
  have hy1 : y < 1 := Int.fract_lt_one x
  have hyhalf : y ≠ 1 / 2 := by simpa using hyirr.ne_rational 1 2
  have hy : IsNormalInBase b y := by
    rcases lt_or_gt_of_ne hyhalf with hlt | hgt
    · exact h y hy0 hlt hyint hyirr b hb hbase
    · apply normal_of_reflect (by omega) hy0 hy1 hyirr
      have hzr : Irrational (1 - y) := by simpa using hyirr.intCast_sub 1
      exact h (1 - y) (by linarith) (by linarith) (isIntegral_one.sub hyint) hzr b hb hbase
  simpa only [y, Int.fract, sub_add_cancel] using normal_add_int ⌊x⌋ hy
