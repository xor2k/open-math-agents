import OMAStatements.S_mo_163874
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter

namespace OMA.HartreeAux

private theorem interpolation (X : Type) [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (p B : ℝ) (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hbound : ∀ x, |f x| ≤ B)
    (h₂ : Integrable (fun x => |f x| ^ 2) μ)
    (hₚ : Integrable (fun x => |f x| ^ p) μ) :
    (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤
      ((∫ x, |f x| ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / p) * B ^ (1 - 2 / p) := by
  have hp₀ : 0 < p := by linarith
  have hs : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hpoint (x : X) : |f x| ^ p ≤ |f x| ^ 2 * B ^ (p - 2) := by
    calc
      |f x| ^ p = |f x| ^ (2 + (p - 2)) := by rw [show 2 + (p - 2) = p by ring]
      _ = |f x| ^ 2 * |f x| ^ (p - 2) := by
        rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) hs, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hbound x) hs) (sq_nonneg _)
  have hInt : (∫ x, |f x| ^ p ∂μ) ≤ (∫ x, |f x| ^ 2 ∂μ) * B ^ (p - 2) := by
    rw [← integral_mul_const]
    exact integral_mono hₚ (h₂.mul_const _) hpoint
  have hnon : 0 ≤ ∫ x, |f x| ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hmass : (1 / 2 : ℝ) * (2 / p) = 1 / p := by ring
  have hpow : (p - 2) * (1 / p) = 1 - 2 / p := by field_simp
  calc
    (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤
        ((∫ x, |f x| ^ 2 ∂μ) * B ^ (p - 2)) ^ (1 / p) :=
      Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
        hInt (div_nonneg zero_le_one hp₀.le)
    _ = _ := by
      rw [Real.mul_rpow hnon (Real.rpow_nonneg hB _), ← Real.rpow_mul hB, hpow,
        ← Real.rpow_mul hnon, hmass]

private theorem timeIntegral (R : ℝ) (hR : 1 ≤ R) :
    (∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2) =
      2 - 2 * R ^ (-(1 / 2 : ℝ)) := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) R) : 0 ≤ t := by
    rw [Set.uIcc_of_le hR] at ht
    exact le_trans (by norm_num) ht.1
  calc
    (∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2) =
        ∫ t in (1 : ℝ)..R, t ^ (-(3 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      change (t ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ (-(3 / 2 : ℝ))
      rw [← Real.rpow_two, ← Real.rpow_mul (hpos t ht)]
      norm_num
    _ = _ := by
      rw [integral_rpow (r := -(3 / 2 : ℝ)) (Or.inr ⟨by norm_num, by
        rw [Set.uIcc_of_le hR]
        simp⟩)]
      norm_num [Real.one_rpow]
      ring

end OMA.HartreeAux

theorem OMA.solution : type_of% @OMA.S_mo_163874.main := by
  refine ⟨OMA.HartreeAux.interpolation, ?_, OMA.HartreeAux.timeIntegral, ?_⟩
  · intro M C t hM hC ht
    have ht₀ : 0 ≤ t := le_trans (by norm_num) ht
    constructor
    · rw [Real.mul_rpow hC (Real.rpow_nonneg ht₀ _), ← Real.rpow_mul ht₀]
      ring_nf
    · rw [Real.mul_rpow hC (Real.rpow_nonneg ht₀ _), ← Real.rpow_mul ht₀]
      ring_nf
  · have hconst : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have hlim := hconst.sub
      (hconst.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
    have hlim' : Tendsto (fun R : ℝ => 2 - 2 * R ^ (-(1 / 2 : ℝ))) atTop (nhds 2) := by
      simpa using hlim
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (OMA.HartreeAux.timeIntegral R hR).symm
