import OMAStatements.S_mo_392192
import Mathlib

open OMA.S_mo_392192

namespace DensityProof

local instance (F : PolarField) : Field F.K :=
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Inv F.K := ⟨F.inv⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  Field.ofMinimalAxioms F.K F.add_assoc F.zero_add
    (fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a))
    F.mul_assoc F.mul_comm F.one_mul F.mul_inv F.inv_zero F.left_distrib
    ⟨F.one, F.zero, F.one_ne_zero⟩

private theorem natPower (F : PolarField) (a : F.K) (n : ℕ) :
    OMA.S_mo_392192.npow F a n = a ^ n := by
  induction n with
  | zero => exact (pow_zero a).symm
  | succ n ih =>
    rw [pow_succ]
    exact congrArg (fun x => x * a) ih

private theorem intPower (F : PolarField) (a : F.K) (w : ℤ) :
    OMA.S_mo_392192.zpow F a w = a ^ w := by
  cases w with
  | ofNat n =>
    exact (natPower F a n).trans (zpow_natCast a n).symm
  | negSucc n =>
    rw [zpow_negSucc]
    exact congrArg (fun x => x⁻¹) (natPower F a (n + 1))

private theorem characters (F : PolarField) (G : DetGroup F) (w w1 w2 : ℤ)
    (A B : G.G) :
    densityChar G w (G.mul A B) = F.mul (densityChar G w A) (densityChar G w B) ∧
    orientChar G (G.mul A B) = F.mul (orientChar G A) (orientChar G B) ∧
    pseudoDensityChar G w (G.mul A B) =
      F.mul (pseudoDensityChar G w A) (pseudoDensityChar G w B) ∧
    detChar G w (G.mul A B) = F.mul (detChar G w A) (detChar G w B) ∧
    densityChar G (w1 + w2) A = F.mul (densityChar G w1 A) (densityChar G w2 A) ∧
    F.mul (orientChar G A) (orientChar G A) = F.one ∧
    pseudoDensityChar G 1 A = G.det A ∧
    densityChar G (2 * w) A = detChar G (2 * w) A ∧
    pseudoDensityChar G (2 * w + 1) A = detChar G (2 * w + 1) A := by
  have hd : densityChar G w (G.mul A B) =
      F.mul (densityChar G w A) (densityChar G w B) := by
    simp only [densityChar, G.det_mul, F.abs_mul, intPower]
    exact mul_zpow _ _ w
  have hs : orientChar G (G.mul A B) = F.mul (orientChar G A) (orientChar G B) := by
    simp only [orientChar, G.det_mul, F.sgn_mul]
  have hpolar : F.sgn (G.det A) * F.abs (G.det A) = G.det A :=
    F.sgn_mul_abs _
  have hsquare : F.sgn (G.det A) ^ (2 : ℕ) = 1 := by
    rw [pow_two]
    exact F.sgn_sq _ (G.det_ne_zero A)
  have heven : F.abs (G.det A) ^ (2 * w) = G.det A ^ (2 * w) := by
    rw [zpow_mul, zpow_mul]
    congr 1
    calc
      F.abs (G.det A) ^ (2 : ℤ) =
          (F.sgn (G.det A) * F.abs (G.det A)) ^ (2 : ℤ) := by
        simp only [zpow_ofNat, mul_pow, hsquare, one_mul]
      _ = G.det A ^ (2 : ℤ) := by rw [hpolar]
  refine ⟨hd, hs, ?_, ?_, ?_, F.sgn_sq _ (G.det_ne_zero A), ?_, ?_, ?_⟩
  · rw [pseudoDensityChar, hs, hd]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [detChar, G.det_mul, intPower]
    exact mul_zpow _ _ w
  · simp only [densityChar, intPower]
    exact zpow_add₀ (F.abs_ne_zero _ (G.det_ne_zero A)) _ _
  · simp only [pseudoDensityChar, orientChar, densityChar, intPower, zpow_one]
    exact hpolar
  · simpa only [densityChar, detChar, intPower] using heven
  · simp only [pseudoDensityChar, orientChar, densityChar, detChar, intPower]
    change F.sgn (G.det A) * F.abs (G.det A) ^ (2 * w + 1) =
      G.det A ^ (2 * w + 1)
    rw [zpow_add_one₀ (F.abs_ne_zero _ (G.det_ne_zero A)),
      zpow_add_one₀ (G.det_ne_zero A), ← heven]
    calc
      _ = F.abs (G.det A) ^ (2 * w) * (F.sgn (G.det A) * F.abs (G.det A)) := by
        ac_rfl
      _ = _ := congrArg (fun x => F.abs (G.det A) ^ (2 * w) * x) hpolar

theorem mainRest : type_of% @OMA.S_mo_392192.main := by
  refine ⟨characters, ?_, ?_, ?_⟩
  · intro F G Atl χ
    have hm (A B : G.G) : χ.chi (G.mul A B) = χ.chi A * χ.chi B :=
      χ.chi_mul A B
    refine ⟨?_, ?_⟩
    · intro s hs
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j A
        change (χ.chi A)⁻¹ * s i = (χ.chi (G.mul (Atl.g j i) A))⁻¹ * s j
        have hji : s j = χ.chi (Atl.g j i) * s i := hs j i
        rw [hm, mul_inv_rev, mul_assoc, hji, inv_mul_cancel_left₀ (χ.chi_ne_zero _)]
      · intro i A B
        change (χ.chi (G.mul A B))⁻¹ * s i = (χ.chi B)⁻¹ * ((χ.chi A)⁻¹ * s i)
        rw [hm, mul_inv_rev, mul_assoc]
      · intro i
        change (χ.chi G.one)⁻¹ * s i = s i
        rw [χ.chi_one]
        exact (congrArg (fun x : F.K => x * s i) inv_one).trans (one_mul _)
    · intro σ hσ
      have hbase (i : Atl.I) (A : G.G) :
          σ i A = (χ.chi A)⁻¹ * σ i G.one := by
        have h : σ i (G.mul G.one A) = (χ.chi A)⁻¹ * σ i G.one :=
          hσ.2 i G.one A
        rwa [G.one_mul] at h
      refine ⟨?_, fun i A => (hbase i A).symm⟩
      intro i j
      change σ i G.one = χ.chi (Atl.g i j) * σ j G.one
      have h : σ j G.one = σ i (Atl.g i j) := by
        simpa only [G.mul_one] using hσ.1 j i G.one
      rw [h, hbase i (Atl.g i j), mul_inv_cancel_left₀ (χ.chi_ne_zero _)]
  · intro F G Atl h w i j
    rw [pseudoDensityChar, h i j, F.one_mul]
  · intro F
    constructor
    · intro s0 s1 hp hn
      have h0 : s0 = s1 := by simpa only [F.sgn_one, F.one_mul] using hp
      have hneg : s1 = (-1 : F.K) * s1 := by
        rw [F.sgn_neg_one, h0] at hn
        exact hn
      have hz : ((1 : F.K) + 1) * s1 = 0 := by
        have hneg' : s1 = -s1 := by simpa only [neg_one_mul] using hneg
        calc
          _ = s1 + s1 := by rw [add_mul, one_mul]
          _ = s1 + -s1 := congrArg (fun x => s1 + x) hneg'
          _ = 0 := add_neg_cancel _
      have h1 := (mul_eq_zero.mp hz).resolve_left F.two_ne_zero
      exact ⟨h0.trans h1, h1⟩
    · intro w
      simp only [F.abs_one, F.abs_neg_one, intPower]
      change (1 : F.K) = 1 ^ w * 1 ∧ (1 : F.K) = 1 ^ w * 1 ∧ (1 : F.K) ≠ 0
      simp

end DensityProof

theorem OMA.solution : type_of% @OMA.S_mo_392192.main :=
  DensityProof.mainRest
