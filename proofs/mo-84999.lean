import OMAStatements.S_mo_84999

namespace OMA.P_mo_84999

open Filter Topology OMA.S_mo_84999

private lemma half_pow_le_sum {n : ℕ} {P : Fin 3 → ℝ}
    (hP : ∀ i, 0 < P i) (hzero : P 0 = 1 / 2)
    {s : Finset (Fin n → Fin 3)} (hw : (fun _ => 0) ∈ s) :
    (1 / 2 : ℝ) ^ n ≤ ∑ x ∈ s, prodProb P x := by
  calc
    (1 / 2 : ℝ) ^ n = prodProb P (fun _ : Fin n => 0) := by simp [prodProb, hzero]
    _ ≤ _ := Finset.single_le_sum
      (f := prodProb P) (fun x _ => Finset.prod_nonneg fun i _ => (hP (x i)).le) hw

private lemma rate_le_log_two {n : ℕ} (hn : 0 < n) {e : ℝ} (he : (1 / 2 : ℝ) ^ n ≤ e) :
    -(1 / (n : ℝ)) * Real.log e ≤ Real.log 2 := by
  have hlog := Real.log_le_log (by positivity) he
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [neg_mul, neg_le, one_div, inv_mul_eq_div, le_div_iff₀ hn']
  simpa only [mul_neg, neg_mul, mul_comm] using hlog

end OMA.P_mo_84999

open Filter Topology OMA.S_mo_84999 OMA.P_mo_84999 in
/-- Repeating the symbol with common mass `1/2` gives a word of probability `2⁻ⁿ` under each law,
so one error is at least `2⁻ⁿ` even though both divergences exceed `log 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84999.main) := by
  classical
  intro h
  let p : Fin 3 → ℝ := ![1 / 2, 4 / 9, 1 / 18]
  let q : Fin 3 → ℝ := ![1 / 2, 1 / 18, 4 / 9]
  have hp : ∀ i, 0 < p i := by
    intro i
    fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> norm_num [q]
  have hp_sum : ∑ i, p i = 1 := by norm_num [Fin.sum_univ_three, p, Matrix.cons_val_two]
  have hq_sum : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_three, q, Matrix.cons_val_two]
  have hpq : p ≠ q := by
    intro heq
    have hfirst := congrFun heq (1 : Fin 3)
    norm_num [p, q] at hfirst
  have hlog_eight : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog_eighth : Real.log (1 / 8) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, hlog_eight]
  have hKL : KL p q = 7 / 6 * Real.log 2 ∧ KL q p = 7 / 6 * Real.log 2 := by
    constructor <;>
      norm_num [KL, Fin.sum_univ_three, p, q, Matrix.cons_val_two, hlog_eight, hlog_eighth] <;>
      ring
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : Real.log 2 < 7 / 6 * Real.log 2 := by linarith
  obtain ⟨A, _, _, hα, hβ⟩ := h 3 p q hp hq hp_sum hq_sum hpq
  rw [hKL.2] at hα
  rw [hKL.1] at hβ
  have hα' := hα.eventually (eventually_gt_nhds hgap)
  have hβ' := hβ.eventually (eventually_gt_nhds hgap)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hα'.and hβ')
  let n := N + 1
  have ⟨hαn, hβn⟩ := hN n (Nat.le_succ N)
  have hn : 0 < n := Nat.succ_pos N
  by_cases hw : (fun _ : Fin n => (0 : Fin 3)) ∈ A n
  · exact hβn.not_ge (rate_le_log_two hn (half_pow_le_sum hq (by simp [q]) hw))
  · have hw' : (fun _ : Fin n => (0 : Fin 3)) ∈ (A n)ᶜ := Finset.mem_compl.mpr hw
    exact hαn.not_ge (rate_le_log_two hn (half_pow_le_sum hp (by simp [p]) hw'))
