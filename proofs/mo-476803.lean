import OMAStatements.S_mo_476803
import Mathlib

namespace OMAPort476803

open MeasureTheory

/-- Volume count: a cover of a ball of radius 2 by `k` unit balls needs `2 ^ n ≤ k`. -/
theorem two_pow_le (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n) (k : ℕ)
    (hk : OMA.S_mo_476803.CoversWith E k) : 2 ^ n ≤ k := by
  borelize E
  obtain ⟨S, hS, hcov⟩ := hk 0 1 one_pos
  set μ : Measure E := Measure.addHaar with hμ
  set m := μ (Metric.closedBall (0 : E) 1) with hm
  have hmpos : 0 < m := Metric.measure_closedBall_pos μ 0 one_pos
  have hmfin : m < ⊤ := measure_closedBall_lt_top
  have h1 : μ (Metric.closedBall (0 : E) (2 * 1)) = ENNReal.ofReal (2 ^ Module.finrank ℝ E) * m :=
    Measure.addHaar_closedBall_mul μ 0 (by norm_num) (by norm_num)
  have h2 : μ (⋃ s ∈ S, Metric.closedBall s 1) ≤ ∑ s ∈ S, μ (Metric.closedBall s 1) :=
    measure_biUnion_finset_le S _
  have h3 : ∑ s ∈ S, μ (Metric.closedBall s 1) = (S.card : ENNReal) * m := by
    rw [Finset.sum_congr rfl (fun s _ => Measure.addHaar_closedBall_center μ s 1)]
    simp [hm]
  have h4 : ENNReal.ofReal (2 ^ Module.finrank ℝ E) * m ≤ (S.card : ENNReal) * m := by
    rw [← h1, ← h3]
    exact (measure_mono hcov).trans h2
  have h5 : ENNReal.ofReal (2 ^ Module.finrank ℝ E) ≤ (S.card : ENNReal) :=
    (ENNReal.mul_le_mul_iff_left hmpos.ne' hmfin.ne).1 h4
  rw [hE] at h5
  have h6 : ENNReal.ofReal (2 ^ n) = ((2 ^ n : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [h6] at h5
  have h7 : 2 ^ n ≤ S.card := by exact_mod_cast h5
  exact h7.trans hS

/-- The sup norm ball of radius `2 * r` is covered by the `2 ^ n` balls centred at `x ± r`. -/
theorem sup_covers (n : ℕ) (k : ℕ) (hk : 2 ^ n ≤ k) :
    OMA.S_mo_476803.CoversWith (Fin n → ℝ) k := by
  intro x r hr
  classical
  refine ⟨(Finset.univ : Finset (Fin n → Bool)).image
    (fun σ => fun i => x i + (if σ i then r else -r)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simpa using hk
  · intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)] at hy
    simp only [Set.mem_iUnion]
    refine ⟨fun i => x i + (if decide (x i ≤ y i) then r else -r),
      Finset.mem_image.2 ⟨fun i => decide (x i ≤ y i), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have h := hy i
    rw [Real.dist_eq, abs_le] at h ⊢
    by_cases hc : x i ≤ y i
    · simp only [hc, decide_true, if_true]
      constructor <;> linarith [h.1, h.2]
    · simp only [hc, decide_false, Bool.false_eq_true, if_false]
      constructor <;> linarith [h.1, h.2]

end OMAPort476803

theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  intro n _ E _ _ _ hE C _ hk
  exact OMAPort476803.sup_covers n _ (OMAPort476803.two_pow_le n E hE _ hk)
