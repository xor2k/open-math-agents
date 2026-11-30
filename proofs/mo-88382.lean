import OMAStatements.S_mo_88382
import Mathlib

namespace OMA.P_mo_88382

open Finset OMA.S_mo_88382
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- capped count of valid coupons in a word -/
def capSum (d : I → ℕ) {t : ℕ} (w : Fin t → I) : ℕ := ∑ i, min (d i) (hits w i)

/-- probability mass of words of length t that have not stopped -/
noncomputable def term (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → I, if capSum d w < k then ∏ j, p (w j) else 0

lemma drawMean_eq (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p k d = ∑' t, term p k d t := rfl

lemma hits_cons {t : ℕ} (a : I) (w : Fin t → I) (i : I) :
    hits (Fin.cons a w : Fin (t + 1) → I) i = hits w i + (if a = i then 1 else 0) := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma capSum_cons_zero {t : ℕ} (d : I → ℕ) (a : I) (w : Fin t → I) (ha : d a = 0) :
    capSum d (Fin.cons a w : Fin (t + 1) → I) = capSum d w := by
  unfold capSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hits_cons]
  by_cases h : a = i
  · subst h; simp [ha]
  · simp [h]

lemma capSum_cons_pos {t : ℕ} (d : I → ℕ) (a : I) (w : Fin t → I) (ha : d a ≠ 0) :
    capSum d (Fin.cons a w : Fin (t + 1) → I) = capSum (takeOne d a) w + 1 := by
  unfold capSum
  have : ∀ i, min (d i) (hits (Fin.cons a w : Fin (t + 1) → I) i)
      = min (takeOne d a i) (hits w i) + (if a = i then 1 else 0) := by
    intro i
    rw [hits_cons]
    by_cases h : a = i
    · subst h; simp only [takeOne, Function.update_self, if_true]; omega
    · simp [h, takeOne, Function.update_of_ne (Ne.symm h)]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma term_zero_k (p : I → ℝ≥0∞) (d : I → ℕ) (t : ℕ) : term p 0 d t = 0 := by
  simp [term]

lemma term_zero_t (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) : term p (k + 1) d 0 = 1 := by
  simp [term, capSum, hits]

lemma term_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) :
    term p (k + 1) d (t + 1) = ∑ a, p a *
      (if d a = 0 then term p (k + 1) d t else term p k (takeOne d a) t) := by
  unfold term
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => I)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv_apply]
  by_cases ha : d a = 0
  · simp only [ha, if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (Fin.consEquiv (fun _ : Fin (t + 1) => I)) (a, w) = Fin.cons a w from rfl]
    rw [capSum_cons_zero d a w ha, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp
  · simp only [ha, if_false, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (Fin.consEquiv (fun _ : Fin (t + 1) => I)) (a, w) = Fin.cons a w from rfl]
    rw [capSum_cons_pos d a w ha, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | simp

lemma decomp (p : I → ℝ≥0∞) (d : I → ℕ) (x : ℝ≥0∞) (v : I → ℝ≥0∞) :
    ∑ a, p a * (if d a = 0 then x else v a)
      = rejected p d * x + ∑ a, (if d a = 0 then 0 else p a * v a) := by
  unfold rejected
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma drawMean_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p (k + 1) d = 1 + rejected p d * drawMean p (k + 1) d
      + ∑ a, (if d a = 0 then 0 else p a * drawMean p k (takeOne d a)) := by
  calc drawMean p (k + 1) d = 1 + ∑' t, term p (k + 1) d (t + 1) := by
        rw [drawMean_eq, tsum_eq_zero_add' ENNReal.summable, term_zero_t]
    _ = 1 + ∑ a, p a * (if d a = 0 then drawMean p (k + 1) d else drawMean p k (takeOne d a)) := by
        simp only [term_succ]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.tsum_mul_left]
        split_ifs <;> rfl
    _ = _ := by rw [decomp, add_assoc]

lemma prefix_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (n : ℕ) :
    ∑ t ∈ range (n + 1), term p (k + 1) d t = 1 + rejected p d * ∑ t ∈ range n, term p (k + 1) d t
      + ∑ a, (if d a = 0 then 0 else p a * ∑ t ∈ range n, term p k (takeOne d a) t) := by
  rw [Finset.sum_range_succ', term_zero_t]
  simp only [term_succ]
  rw [Finset.sum_comm, add_comm, add_assoc, ← decomp]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  split_ifs <;> rfl

theorem draw_eq_value (p : I → ℝ≥0∞) : ∀ k d, drawMean p k d = value p k d := by
  intro k
  induction k with
  | zero => intro d; simp [drawMean_eq, term_zero_k, value]
  | succ k ih =>
    intro d
    set ρ := rejected p d
    set B := ∑ a, (if d a = 0 then 0 else p a * value p k (takeOne d a))
    have hB : ∑ a, (if d a = 0 then 0 else p a * drawMean p k (takeOne d a)) = B := by
      simp only [B, ih]
    set D := drawMean p (k + 1) d
    have hD : D = (1 + B) + ρ * D := by
      have := drawMean_succ p k d
      rw [hB] at this
      calc D = _ := this
        _ = _ := by ring
    have hv : value p (k + 1) d = (1 + B) * ∑' n, ρ ^ n := by
      rw [ENNReal.tsum_geometric]; simp only [value, B, ρ]; ring
    rw [hv]
    apply le_antisymm
    · -- upper bound via truncated sums
      have hup : ∀ n, ∑ t ∈ range n, term p (k + 1) d t ≤ (1 + B) * ∑ m ∈ range n, ρ ^ m := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [prefix_succ]
          have hB' : ∑ a, (if d a = 0 then 0 else p a * ∑ t ∈ range n, term p k (takeOne d a) t)
              ≤ B := by
            rw [← hB]
            refine Finset.sum_le_sum fun a _ => ?_
            split_ifs
            · exact le_rfl
            · gcongr; exact ENNReal.sum_le_tsum _
          calc 1 + ρ * ∑ t ∈ range n, term p (k + 1) d t
                + ∑ a, (if d a = 0 then 0 else p a * ∑ t ∈ range n, term p k (takeOne d a) t)
              ≤ 1 + ρ * ((1 + B) * ∑ m ∈ range n, ρ ^ m) + B := by gcongr
            _ = (1 + B) * ∑ m ∈ range (n + 1), ρ ^ m := by rw [geom_sum_succ]; ring
      show drawMean p (k + 1) d ≤ _
      rw [drawMean_eq, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      exact iSup_mono hup
    · rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      refine iSup_le fun m => ?_
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [geom_sum_succ]
        conv_rhs => rw [hD]
        calc (1 + B) * (ρ * ∑ i ∈ range m, ρ ^ i + 1) = (1 + B) + ρ * ((1 + B) * ∑ i ∈ range m, ρ ^ i) := by
              ring
          _ ≤ (1 + B) + ρ * D := by gcongr

lemma capacity_take (p : I → ℝ≥0∞) (d : I → ℕ) (a : I) (hd : d a ≠ 0) (hp : p a ≠ 0) :
    capacity p d = capacity p (takeOne d a) + 1 := by
  unfold capacity
  have : ∀ i, (if p i = 0 then 0 else d i)
      = (if p i = 0 then 0 else takeOne d a i) + (if a = i then 1 else 0) := by
    intro i
    by_cases h : a = i
    · subst h; simp only [hp, if_false, takeOne, Function.update_self, if_true]; omega
    · simp [h, takeOne, Function.update_of_ne (Ne.symm h)]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem value_fin (p : I → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ k d, (value p k d ≠ ∞ ↔ k ≤ capacity p d) := by
  have hpt : ∀ i, p i ≠ ∞ := by
    intro i
    have : p i ≤ 1 := hp ▸ Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  intro k
  induction k with
  | zero => intro d; simp [value]
  | succ k ih =>
    intro d
    set ρ := rejected p d
    set Q := ∑ i, (if d i = 0 then 0 else p i)
    have hsplit : ρ + Q = 1 := by
      rw [← hp]; simp only [ρ, Q, rejected, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hρ1 : ρ < 1 ↔ ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
      have hρle : ρ ≤ 1 := hsplit ▸ le_self_add
      have hQ : Q ≠ 0 ↔ ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
        simp only [Q, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
        constructor
        · rintro ⟨i, hi⟩; refine ⟨i, ?_, ?_⟩ <;> intro h <;> simp [h] at hi
        · rintro ⟨i, h1, h2⟩; exact ⟨i, by simp [h1, h2]⟩
      rw [← hQ, lt_iff_le_and_ne]
      simp only [hρle, true_and]
      constructor
      · intro h hQ0; rw [hQ0, add_zero] at hsplit; exact h hsplit
      · intro hQ0 h; rw [h] at hsplit
        exact hQ0 ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsplit.trans (add_zero 1).symm))
    have hcap1 : 1 ≤ capacity p d ↔ ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
      rw [Nat.one_le_iff_ne_zero]
      simp only [capacity, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
      constructor
      · rintro ⟨i, hi⟩; refine ⟨i, ?_, ?_⟩ <;> intro h <;> simp [h] at hi
      · rintro ⟨i, h1, h2⟩; exact ⟨i, by simp [h1, h2]⟩
    have hinv : (1 - ρ)⁻¹ ≠ ∞ ↔ ρ < 1 := by
      rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
    have hinv0 : (1 - ρ)⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.sub_ne_top ENNReal.one_ne_top
    set B := ∑ a, (if d a = 0 then 0 else p a * value p k (takeOne d a))
    have hBt : B ≠ ∞ ↔ ∀ a, d a ≠ 0 → p a ≠ 0 → value p k (takeOne d a) ≠ ∞ := by
      simp only [B, ne_eq, ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_exists]
      refine forall_congr' fun a => ?_
      by_cases h1 : d a = 0
      · simp [h1]
      · simp only [h1, if_false, not_false_eq_true, true_implies, ENNReal.mul_eq_top, hpt a,
          false_and, or_false]
        tauto
    have hval : value p (k + 1) d = (1 - ρ)⁻¹ * (1 + B) := rfl
    rw [hval, ne_eq, ENNReal.mul_eq_top]
    simp only [hinv0, ne_eq, not_false_eq_true, true_and, add_eq_zero, one_ne_zero, false_and,
      and_true, ENNReal.add_eq_top, ENNReal.one_ne_top, false_or, not_or]
    rw [← ne_eq, hBt, ← ne_eq, hinv, hρ1]
    constructor
    · rintro ⟨hall, i, hi1, hi2⟩
      have := (ih _).1 (hall i hi1 hi2)
      have := capacity_take p d i hi1 hi2
      omega
    · intro hk
      refine ⟨fun a h1 h2 => (ih _).2 ?_, (hcap1.1 (by omega))⟩
      have := capacity_take p d a h1 h2
      omega

end OMA.P_mo_88382

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hp _ _ _
  refine ⟨OMA.P_mo_88382.draw_eq_value p N d, ?_⟩
  rw [OMA.P_mo_88382.draw_eq_value p N d]
  exact OMA.P_mo_88382.value_fin p hp N d
