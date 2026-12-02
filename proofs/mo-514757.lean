import OMAStatements.S_mo_514757
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_514757
open scoped BigOperators

private theorem interior_start {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ)
    (hx : inCube x) :
    0 < shrink ε x ∧ shrink ε x < 1 ∧ sameCell ε x (interiorStart ε x) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) →
        sameCell ε x y := by
  let B : ℝ := 1 + ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2|
  let s := shrink ε x
  have hnonneg (p : Fin n × Fin n) : 0 ≤ slackReciprocal ε |x p.1 - x p.2| := by
    unfold slackReciprocal
    split_ifs with h
    · exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
    · exact le_rfl
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnonneg p)
  have hden : 0 < 2 * B := by linarith
  have hsDef : s = 1 / (2 * B) := rfl
  have hsPos : 0 < s := by
    rw [hsDef]
    exact div_pos one_pos hden
  have hsLt : s < 1 := by
    rw [hsDef]
    exact (div_lt_iff₀ hden).2 (by linarith)
  have ha : 0 ≤ 1 - s := sub_nonneg.mpr hsLt.le
  -- Each strict threshold gap contributes its reciprocal to the sum.
  have hgap (i j : Fin n) (h : ε < x i - x j) : 2 * s ≤ x i - x j - ε := by
    have hdpos : 0 < x i - x j := hε.trans h
    have hd : 0 < x i - x j - ε := sub_pos.mpr h
    have hterm : slackReciprocal ε |x i - x j| ≤
        ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2| :=
      Finset.single_le_sum (fun p _ => hnonneg p) (Finset.mem_univ (i, j))
    rw [abs_of_pos hdpos, slackReciprocal, if_pos h] at hterm
    have hrec : (x i - x j - ε)⁻¹ ≤ B :=
      hterm.trans (le_add_of_nonneg_left zero_le_one)
    have hprod : 1 ≤ B * (x i - x j - ε) := by
      calc
        1 = (x i - x j - ε)⁻¹ * (x i - x j - ε) := (inv_mul_cancel₀ hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hrec hd.le
    rw [hsDef, ← mul_div_assoc]
    exact (div_le_iff₀ hden).2 (by nlinarith only [hprod])
  let z := interiorStart ε x
  have hz (i : Fin n) : z i = (1 - s) * x i + s / 2 := rfl
  have hdiff (i j : Fin n) : z i - z j = (1 - s) * (x i - x j) := by
    rw [hz i, hz j]
    ring
  have hcoord (i : Fin n) : s / 2 ≤ z i ∧ z i ≤ 1 - s / 2 := by
    have hlo := mul_nonneg ha (hx i).1
    have hhi := mul_le_mul_of_nonneg_left (hx i).2 ha
    rw [hz]
    constructor <;> linarith only [hlo, hhi]
  -- The cube faces have clearance at least s/2, and the thresholds at least min(s, sε).
  let r : ℝ := min (s / 2) (s * ε / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrcoord : r ≤ s / 2 := min_le_left _ _
  have hrweak : r ≤ s * ε / 2 := min_le_right _ _
  have hball (y : Fin n → ℝ) (hy : ∀ i, |y i - z i| < r) : sameCell ε x y := by
    have hdelta (i : Fin n) : -r < y i - z i ∧ y i - z i < r := abs_lt.mp (hy i)
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨hlo, hhi⟩ := hcoord i
      obtain ⟨hdlo, hdhi⟩ := hdelta i
      exact ⟨by linarith only [hlo, hdlo, hrcoord], by linarith only [hhi, hdhi, hrcoord]⟩
    · have hpos (i j : Fin n) : ε < y i - y j ↔ ε < x i - x j := by
        have hcloseLow : z i - z j - 2 * r < y i - y j := by
          linarith only [(hdelta i).1, (hdelta j).2]
        have hcloseHigh : y i - y j < z i - z j + 2 * r := by
          linarith only [(hdelta i).2, (hdelta j).1]
        rw [hdiff] at hcloseLow hcloseHigh
        by_cases h : ε < x i - x j
        · have hs_le := hgap i j h
          have hd : x i - x j ≤ 1 := by linarith only [(hx i).2, (hx j).1]
          have hsd := mul_le_mul_of_nonneg_left hd hsPos.le
          have hypos : ε < y i - y j := by nlinarith only [hs_le, hsd, hcloseLow, hrcoord]
          exact iff_of_true hypos h
        · have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt h) ha
          have hylt : y i - y j < ε := by nlinarith only [hmul, hcloseHigh, hrweak]
          exact iff_of_false hylt.not_gt h
      intro i j
      have hreverse (a b : ℝ) : a - b < -ε ↔ ε < b - a := by
        constructor <;> intro h <;> linarith only [h]
      simp only [comparison, hreverse, hpos]
  refine ⟨hsPos, hsLt, hball z ?_, r, hr, hball⟩
  intro i
  simpa only [sub_self, abs_zero] using hr

private theorem comparison_eq_zero {ε d : ℝ} (hl : -ε ≤ d) (hu : d ≤ ε) :
    comparison ε d = 0 := by
  simp [comparison, not_lt_of_ge hl, not_lt_of_ge hu]

private theorem small_step {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ a : ℝ, 0 < a ∧ sameCell ε (0 : Fin n → ℝ) (fun i => a * w i) := by
  let S : ℝ := 1 + ∑ i, w i
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hw i)
  let a : ℝ := min 1 ε / S
  have ha : 0 < a := div_pos (lt_min zero_lt_one hε) hS
  have hnonneg (i : Fin n) : 0 ≤ a * w i := mul_nonneg ha.le (hw i)
  have hbound (i : Fin n) : a * w i ≤ min 1 ε := by
    have hwi : w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    have hwiS : w i ≤ S := hwi.trans (le_add_of_nonneg_left zero_le_one)
    calc
      a * w i ≤ a * S := mul_le_mul_of_nonneg_left hwiS ha.le
      _ = min 1 ε := div_mul_cancel₀ _ hS.ne'
  refine ⟨a, ha, fun i => ⟨hnonneg i, (hbound i).trans (min_le_left _ _)⟩, ?_⟩
  intro i j
  have hi := (hbound i).trans (min_le_right 1 ε)
  have hj := (hbound j).trans (min_le_right 1 ε)
  have hzero : comparison ε 0 = 0 := comparison_eq_zero (by linarith) hε.le
  simp only [Pi.zero_apply, sub_self, hzero]
  exact comparison_eq_zero (by linarith [hnonneg i]) (by linarith [hnonneg j])

private theorem chord_iff {n : ℕ} {ε : ℝ} (hε : 0 < ε) (v : Fin n → ℝ)
    (hv : ∀ i, v i ≠ 0) : nontrivialChord ε v ↔ uniformSigns (directionSigns v) := by
  constructor
  · rintro ⟨t, ht, hcell⟩
    have hmul (i : Fin n) : 0 < t * v i :=
      lt_of_le_of_ne (hcell.1 i).1 (mul_ne_zero ht (hv i)).symm
    rcases lt_or_gt_of_ne ht with htneg | htpos
    · right
      intro i
      have hvi := ((mul_pos_iff.mp (hmul i)).resolve_left fun h => htneg.not_gt h.1).2
      simp [directionSigns, hvi.not_gt]
    · left
      intro i
      have hvi := ((mul_pos_iff.mp (hmul i)).resolve_right fun h => htpos.not_gt h.1).2
      simp [directionSigns, hvi]
  · rintro (hpos | hneg)
    · have hnonneg (i : Fin n) : 0 ≤ v i := (of_decide_eq_true (hpos i)).le
      obtain ⟨a, ha, hcell⟩ := small_step hε v hnonneg
      exact ⟨a, ha.ne', hcell⟩
    · have hnonneg (i : Fin n) : 0 ≤ -v i := by
        have h : ¬ 0 < v i := by simpa [directionSigns] using hneg i
        exact neg_nonneg.mpr (le_of_not_gt h)
      obtain ⟨a, ha, hcell⟩ := small_step hε (fun i => -v i) hnonneg
      refine ⟨-a, neg_ne_zero.mpr ha.ne', ?_⟩
      simpa only [neg_mul, mul_neg] using hcell

private theorem probability_formula {n : ℕ} (hn : 0 < n) :
    successProbability n = 2 / (2 : ℝ) ^ n := by
  classical
  have hpatterns : Finset.univ.filter (fun s : Fin n → Bool => uniformSigns s) =
      {(fun _ => true), (fun _ => false)} := by
    apply Finset.ext
    intro s
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      uniformSigns, funext_iff]
  have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
    intro h
    have hzero := congrFun h (⟨0, hn⟩ : Fin n)
    cases hzero
  rw [successProbability, hpatterns, Finset.card_pair_eq_two_iff.mpr hne]
  norm_num

private theorem attempts_formula {n : ℕ} (hn : 0 < n) :
    expectedAttempts n = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : successProbability (k + 1) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [probability_formula (Nat.succ_pos k), pow_succ', ← div_div, div_self two_ne_zero,
      one_div]
  have hpos : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hle : ((2 : ℝ) ^ k)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hr : |1 - successProbability (k + 1)| < 1 := by
    rw [hp, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  rw [expectedAttempts, tsum_geometric_of_abs_lt_one hr, sub_sub_cancel, hp, inv_inv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_514757.main := by
  intro n hn ε hε
  exact ⟨interior_start hε, chord_iff hε, probability_formula hn, attempts_formula hn⟩
