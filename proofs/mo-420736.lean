import OMAStatements.S_mo_420736
import Mathlib.Tactic

namespace OMA.S_mo_420736_Sol

open OMA.S_mo_420736

private lemma part1 (f f' f'' : Rat) (hf : 0 < f) :
    (warpedKRad f f'' ≤ 0 ↔ 0 ≤ f'') ∧ (1 ≤ f' → warpedKTan f f' ≤ 0) := by
  refine ⟨?_, ?_⟩
  · unfold warpedKRad
    constructor
    · intro h
      have h1 : 0 ≤ f'' / f := by linarith
      exact (div_nonneg_iff.mp h1).elim (fun ⟨ha, _⟩ => ha) (fun ⟨_, hb⟩ => by linarith)
    · intro h
      have h1 : 0 ≤ f'' / f := div_nonneg h hf.le
      linarith
  · intro hf'
    unfold warpedKTan
    have hnum : 1 - f' * f' ≤ 0 := by nlinarith
    have hden : 0 < f * f := mul_pos hf hf
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

private lemma part2 (r s : Rat) :
    metricB r s * metricB r s - (r * s) * (r * s) = cartesianPerturb r s ∧
    0 ≤ cartesianPerturb r s := by
  have hr : 0 ≤ r * r := mul_self_nonneg r
  have hden : 0 < 1 + r * r := add_pos_of_pos_of_nonneg (by norm_num) hr
  have hne : 1 + r * r ≠ 0 := hden.ne'
  constructor
  · unfold metricB cartesianPerturb psiFn phiFn
    field_simp
    ring
  · have hphi : 0 ≤ phiFn (r * r) := by
      unfold phiFn
      exact div_nonneg (add_nonneg (by norm_num) hr) hden.le
    have hrs : 0 ≤ r * r * s * s := by
      rw [show r * r * s * s = (r * s) * (r * s) by ring]
      exact mul_self_nonneg _
    unfold cartesianPerturb
    exact mul_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hphi) (mul_nonneg hrs (mul_self_nonneg _)))
      (mul_self_nonneg _)

private lemma part3 (r s u v : Rat) (hr : 0 < r) (hs : 0 < s)
    (hden : 0 < u * u * (metricA r * metricA r) + v * v * (metricB r s * metricB r s)) :
    0 < metricB r s ∧ 0 ≤ metricB_rr r s ∧ radialK r s u v ≤ 0 := by
  have hB : 0 < metricB r s := by
    unfold metricB psiFn phiFn
    positivity
  have hBrr : 0 ≤ metricB_rr r s := by
    unfold metricB_rr psiDeriv2
    positivity
  refine ⟨hB, hBrr, ?_⟩
  unfold radialK
  have hnum : -(v * v * metricB r s * metricB_rr r s) ≤ 0 := by
    have : 0 ≤ v * v * metricB r s * metricB_rr r s := by
      have hv : 0 ≤ v * v := mul_self_nonneg v
      positivity
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

private lemma part4_eq (r : Rat) (hr : 0 < r) :
    tangentialK r 1 0 =
      (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) ∧
    0 < tangentialK r 1 0 := by
  have h1 : tangentialK r 1 0 =
      (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
    unfold tangentialK metricA metricB metricB_r metricB_tt psiFn psiDeriv phiFn
    have hden1 : (1 + r * r : Rat) ≠ 0 := by positivity
    have hden2 : (r * r + 1 : Rat) ≠ 0 := by positivity
    have hden3 : (r * r * r * r + 3 * r * r + 1 : Rat) ≠ 0 := by positivity
    have hden4 : (r : Rat) ≠ 0 := hr.ne'
    have hB : r * 1 + r * r * r * ((2 + r * r) / (1 + r * r)) * (1 * 1 * 1) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  positivity

end OMA.S_mo_420736_Sol

theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  refine ⟨OMA.S_mo_420736_Sol.part1, OMA.S_mo_420736_Sol.part2, OMA.S_mo_420736_Sol.part3, ?_, ?_⟩
  · exact OMA.S_mo_420736_Sol.part4_eq
  · norm_num [OMA.S_mo_420736.tangentialK, OMA.S_mo_420736.metricA, OMA.S_mo_420736.metricB,
      OMA.S_mo_420736.metricB_r, OMA.S_mo_420736.metricB_tt, OMA.S_mo_420736.psiFn,
      OMA.S_mo_420736.psiDeriv, OMA.S_mo_420736.phiFn]
