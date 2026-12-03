import OMAStatements.S_mo_202001
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK hint
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [div_one, ENNReal.rpow_one, eLpNorm'_eq_lintegral_enorm, div_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]
    calc
      ∫⁻ y, h y * ‖f y‖ₑ ∂vol
        ≤ ∫⁻ y, K * ‖f y‖ₑ ∂vol := lintegral_mono (fun y => mul_le_mul_left (hK y) _)
      _ = K * ∫⁻ y, ‖f y‖ₑ ∂vol := lintegral_const_mul'' K hf.enorm
  · set q := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_lt
    have hq_lt : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
    have hq_sub : 0 ≤ q - 1 := sub_nonneg.mpr hq_lt.le
    have hq_inv : 0 ≤ 1 / q := div_nonneg zero_le_one (zero_le_one.trans hq_lt.le)
    have h_holder : ∫⁻ y, ‖f y‖ₑ * h y ∂vol ≤
        (∫⁻ y, ‖f y‖ₑ ^ p ∂vol) ^ (1 / p) * (∫⁻ y, h y ^ q ∂vol) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq vol hpq hf.enorm hh.aemeasurable
    have h_row : (∫⁻ y, h y ^ q ∂vol) ^ (1 / q) ≤ K ^ (1 / p) := by
      have h_pt : ∀ y, h y ^ q ≤ K ^ (q - 1) * h y := fun y => by
        calc
          h y ^ q = h y ^ ((q - 1) + 1) := by rw [sub_add_cancel]
          _ = h y ^ (q - 1) * h y ^ (1 : ℝ) := ENNReal.rpow_add_of_nonneg (q - 1) 1 hq_sub zero_le_one
          _ = h y ^ (q - 1) * h y := by rw [ENNReal.rpow_one]
          _ ≤ K ^ (q - 1) * h y := mul_le_mul_left (ENNReal.rpow_le_rpow (hK y) hq_sub) _
      have h_int : ∫⁻ y, h y ^ q ∂vol ≤ K ^ (q - 1) := by
        calc
          ∫⁻ y, h y ^ q ∂vol ≤ ∫⁻ y, K ^ (q - 1) * h y ∂vol := lintegral_mono h_pt
          _ = K ^ (q - 1) * ∫⁻ y, h y ∂vol := lintegral_const_mul (K ^ (q - 1)) hh
          _ ≤ K ^ (q - 1) * 1 := mul_le_mul_right hint _
          _ = K ^ (q - 1) := mul_one _
      have h_exp : (q - 1) * (1 / q) = 1 / p := by
        have h_inv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
        have hq0 : q ≠ 0 := by linarith
        field_simp [hq0] at h_inv ⊢
        linarith
      calc
        (∫⁻ y, h y ^ q ∂vol) ^ (1 / q) ≤ (K ^ (q - 1)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow h_int hq_inv
        _ = K ^ ((q - 1) * (1 / q)) := (ENNReal.rpow_mul K (q - 1) (1 / q)).symm
        _ = K ^ (1 / p) := by rw [h_exp]
    calc
      ∫⁻ y, h y * ‖f y‖ₑ ∂vol = ∫⁻ y, ‖f y‖ₑ * h y ∂vol := by
        refine lintegral_congr (fun y => mul_comm _ _)
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p ∂vol) ^ (1 / p) * (∫⁻ y, h y ^ q ∂vol) ^ (1 / q) := h_holder
      _ = eLpNorm' f p vol * (∫⁻ y, h y ^ q ∂vol) ^ (1 / q) := by
        rw [eLpNorm'_eq_lintegral_enorm]
      _ ≤ eLpNorm' f p vol * K ^ (1 / p) := mul_le_mul_right h_row _
      _ = K ^ (1 / p) * eLpNorm' f p vol := mul_comm _ _
