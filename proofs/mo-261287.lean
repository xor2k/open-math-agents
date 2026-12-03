import OMAStatements.S_mo_261287
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c r w _ hw hr hm h0
  have key : ∀ k, m k = ∑ i : Fin d, w i * r i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < d
      · exact h0 ⟨k, hk⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + d := ⟨k - d, by omega⟩
        rw [hm k']
        have : ∀ j : Fin d, m (k' + (j : ℕ)) = ∑ i : Fin d, w i * r i ^ (k' + (j:ℕ)) :=
          fun j => ih _ (by omega)
        simp_rw [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add, hr i, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]; ring
  refine ⟨∑ i : Fin d, ENNReal.ofReal (w i) • Measure.dirac (r i), ?_, ?_⟩
  · constructor
    simp [ENNReal.sum_lt_top]
  intro k
  have hint : ∀ i : Fin d, Integrable (fun x : ℝ => x ^ k) (ENNReal.ofReal (w i) • Measure.dirac (r i)) :=
    fun i => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hint i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hint i), key k]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
