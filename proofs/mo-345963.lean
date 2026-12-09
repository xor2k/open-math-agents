import OMAStatements.S_mo_345963
import Mathlib

namespace OMA_Helpers

lemma E_ge_one (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ (Real.exp^[m]) x := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp (by linarith)

lemma b2a (m : ℕ) : 1 ≤ (Real.exp^[m]) 1 ∧ 2 * (Real.exp^[m]) 1 ≤ (Real.exp^[m]) 4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set a := (Real.exp^[m]) 1
    set b := (Real.exp^[m]) 4
    have e1 : 2 < Real.exp a := by
      have := Real.exp_one_gt_d9
      have := Real.exp_le_exp.mpr h1
      linarith
    refine ⟨by linarith, ?_⟩
    have : Real.exp (2 * a) ≤ Real.exp b := Real.exp_le_exp.mpr h2
    have e2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by
      rw [← Real.exp_add]; ring_nf
    nlinarith

lemma sqb (m : ℕ) : 2 ≤ (Real.exp^[m]) 2 ∧ ((Real.exp^[m]) 2) ^ 2 ≤ (Real.exp^[m]) 4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set x := (Real.exp^[m]) 2
    set b := (Real.exp^[m]) 4
    have := Real.add_one_le_exp x
    refine ⟨by linarith, ?_⟩
    have e2 : Real.exp x ^ 2 = Real.exp (x + x) := by
      rw [Real.exp_add]; ring
    rw [e2]
    apply Real.exp_le_exp.mpr
    nlinarith

lemma Q (m : ℕ) : ∀ (c y : ℝ), (Real.exp^[m]) c ≤ y → c ≤ (Real.log^[m]) y := by
  induction m with
  | zero => intro c y h; simpa using h
  | succ m ih =>
    intro c y h
    rw [Function.iterate_succ_apply] at h
    have := ih (Real.exp c) y h
    rw [Function.iterate_succ_apply']
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos c) this

open OMA.S_mo_345963 in
lemma entries (m : ℕ) :
    coprimeMatrix 2 m (-2) 0 0 = (Real.exp^[m]) 1 ∧
    coprimeMatrix 2 m (-2) 0 1 = (Real.exp^[m]) 1 ∧
    coprimeMatrix 2 m (-2) 1 0 = (Real.exp^[m]) 4 ∧
    coprimeMatrix 2 m (-2) 1 1 = 0 := by
  have h4 : (1 / ((2:ℕ) : ℂ) ^ (-2 : ℂ)).re = 4 := by
    have : (1 / ((2:ℕ) : ℂ) ^ (-2 : ℂ)) = 4 := by
      rw [Complex.cpow_neg]
      have : ((2:ℕ) : ℂ) ^ (2 : ℂ) = 4 := by
        rw [show (2:ℂ) = ((2:ℕ):ℂ) from rfl, Complex.cpow_natCast]; norm_num
      rw [this]; norm_num
    rw [this]; norm_num
  have h1 : (1 / ((1:ℕ) : ℂ) ^ (-2 : ℂ)).re = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coprimeMatrix]
  · simp [coprimeMatrix]
  · simp [coprimeMatrix]
    congr 1
    simpa using h4
  · simp [coprimeMatrix]

open OMA.S_mo_345963 in
lemma key (m : ℕ) (l : ℝ)
    (hl : Module.End.HasEigenvalue ((coprimeMatrix 2 m (-2)).toLin') l) :
    l ^ 2 = (Real.exp^[m]) 1 * l + (Real.exp^[m]) 1 * (Real.exp^[m]) 4 := by
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  obtain ⟨e00, e01, e10, e11⟩ := entries m
  have hapos := (b2a m).1
  have hv1 := hv.apply_eq_smul
  have hv0 := hv.2
  rw [Matrix.toLin'_apply] at hv1
  have c0 := congrFun hv1 0
  have c1 := congrFun hv1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e00, e01, e10, e11] at c0 c1
  set a := (Real.exp^[m]) 1
  set b := (Real.exp^[m]) 4
  have hv00 : v 0 ≠ 0 := by
    intro h0
    rw [h0] at c0 c1
    have : v 1 = 0 := by
      have : a * v 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    apply hv0
    ext i; fin_cases i <;> simp [h0, this]
  have : (l ^ 2 - (a * l + a * b)) * v 0 = 0 := by
    have : l * (l * v 0) = l * (a * v 0 + a * v 1) := by rw [c0]
    nlinarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hv00

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  rintro ⟨ev, hev, ht⟩
  have h1 := (Metric.tendsto_nhds.mp ht) 1 one_pos
  obtain ⟨m, hm⟩ := h1.exists
  have k := key m _ (hev m)
  obtain ⟨ha, hab⟩ := b2a m
  obtain ⟨hx, hxb⟩ := sqb m
  set l := ev m
  set a := (Real.exp^[m]) 1
  set b := (Real.exp^[m]) 4
  rw [Real.dist_eq] at hm
  have hl0 : l ≠ 0 := by
    intro h
    rw [h] at k
    nlinarith
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg] at hm
    have hla : a ≤ -l := by
      by_contra hc
      push Not at hc
      nlinarith
    have h0 : (Real.exp^[m]) 0 ≤ -l := by
      have : (Real.exp^[m]) 0 ≤ a := Monotone.iterate Real.exp_monotone m (by norm_num)
      linarith
    have := Q m 0 (-l) h0
    rw [abs_lt] at hm
    nlinarith
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos] at hm
    have : (Real.exp^[m]) 2 ≤ l := by
      nlinarith
    have := Q m 2 l this
    rw [abs_lt] at hm
    nlinarith
