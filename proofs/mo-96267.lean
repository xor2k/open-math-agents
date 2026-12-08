import OMAStatements.S_mo_96267
import Mathlib

open OMA.S_mo_96267

namespace OMA_Helpers

theorem gain_factor (courant c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    gainSquared courant c s - 1 =
      courant * (1 - c) * (courant * (2 + 3 * (1 - c)) - 2 * (1 - c)) := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [gainSquared, hs]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_96267.main := by
  refine ⟨?_, ?_, OMA_Helpers.gain_factor, ?_, ?_, ?_, ?_⟩
  · intro u J p v h
    exact h.hasLineDerivAt v
  · intro a b c d
    constructor
    · intro h
      have ha : a = a * d - b * c := by
        simpa [jacobianApply, determinantApply] using congrArg Prod.fst (h (1, 0))
      have hb : b = 0 := by
        simpa [jacobianApply, determinantApply] using congrArg Prod.fst (h (0, 1))
      have hc : c = 0 := by
        simpa [jacobianApply, determinantApply] using congrArg Prod.snd (h (1, 0))
      have hd : d = a * d - b * c := by
        simpa [jacobianApply, determinantApply] using congrArg Prod.snd (h (0, 1))
      have had : a = d := ha.trans hd.symm
      have hfactor : a * (a - 1) = 0 := by
        rw [hb, hc, ← had] at ha
        nlinarith only [ha]
      rcases mul_eq_zero.mp hfactor with hzero | hone
      · exact Or.inl ⟨hzero, hb, hc, had.symm.trans hzero⟩
      · have ha1 : a = 1 := by linarith
        exact Or.inr ⟨ha1, hb, hc, had.symm.trans ha1⟩
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) v <;>
        simp [jacobianApply, determinantApply]
  · intro courant c s hcourant hc hcircle
    have ht : 0 < 1 - c := by linarith
    have hp : 0 < courant * (1 - c) := mul_pos hcourant ht
    have hd : 0 < 2 + 3 * (1 - c) := by linarith
    rw [← sub_nonpos, OMA_Helpers.gain_factor courant c s hcircle, le_div_iff₀ hd]
    rw [← mul_zero (courant * (1 - c)), mul_le_mul_iff_right₀ hp, sub_nonpos]
  · intro courant η hcourant hη
    let t : ℝ := min 1 (min (η / 2) (courant / 2))
    have ht : 0 < t := by
      exact lt_min_iff.mpr ⟨by norm_num, lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
    have ht1 : t ≤ 1 := min_le_left _ _
    have htη : t ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htc : t ≤ courant / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let s := Real.sqrt (t * (2 - t))
    have hs : s ^ 2 = t * (2 - t) := Real.sq_sqrt (mul_nonneg ht.le (by linarith))
    have hcircle : (1 - t) ^ 2 + s ^ 2 = 1 := by
      rw [hs]
      ring
    refine ⟨1 - t, s, hcircle, by linarith, by linarith, ?_⟩
    have hbracket : 0 < courant * (2 + 3 * t) - 2 * t := by
      nlinarith only [htc, hcourant, mul_nonneg hcourant.le ht.le]
    have hgain := mul_pos (mul_pos hcourant ht) hbracket
    rw [← sub_pos, OMA_Helpers.gain_factor _ _ _ hcircle]
    simpa only [sub_sub_cancel] using hgain
  · intro a b center x y lo hi ha hb hab hlc hch hlx hxh hly hyh
    have hcenter : 0 ≤ 1 - a - b := by linarith
    unfold firstOrder
    constructor
    · nlinarith only [mul_nonneg hcenter (sub_nonneg.mpr hlc),
        mul_nonneg ha (sub_nonneg.mpr hlx), mul_nonneg hb (sub_nonneg.mpr hly)]
    · nlinarith only [mul_nonneg hcenter (sub_nonneg.mpr hch),
        mul_nonneg ha (sub_nonneg.mpr hxh), mul_nonneg hb (sub_nonneg.mpr hyh)]
  · intro n w e q h
    dsimp only
    have hdiff : energyAlong w e q h - energyAlong w e q 0 =
        h * (2 * (∑ i, w i * e i * q i) + h * (∑ i, w i * (q i) ^ 2)) := by
      unfold energyAlong
      rw [← Finset.sum_sub_distrib, mul_add]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    refine ⟨hdiff, ?_⟩
    intro hh hB
    rw [← sub_lt_zero, hdiff, lt_div_iff₀ hB]
    rw [← mul_zero h, mul_lt_mul_iff_right₀ hh]
    constructor <;> intro H <;> linarith only [H]
