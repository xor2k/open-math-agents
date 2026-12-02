import OMAStatements.S_mo_261287

open MeasureTheory

namespace OMA.S_mo_261287

-- adapted from `integrable_atom` in proofs/mo-410457.lean
private theorem integrable_weightedDirac (f : ℝ → ℝ) (w x : ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
  (integrable_dirac (f := f) (a := x) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

-- adapted from `integral_atom` in proofs/mo-410457.lean
private theorem integral_weightedDirac (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    (∫ t, f t ∂(ENNReal.ofReal w • Measure.dirac x)) = w * f x := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw, integral_dirac, smul_eq_mul]

end OMA.S_mo_261287

open OMA.S_mo_261287

/-- The weighted powers satisfy the given recurrence, so the weighted Dirac measure
has the prescribed moments by agreement on the initial values. -/
theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _ c roots weights _ hweights hroots hrec hinitial
  let s (k : ℕ) : ℝ := ∑ i : Fin d, weights i * roots i ^ k
  have hsrec (k : ℕ) : s (k + d) = ∑ j : Fin d, c j * s (k + (j : ℕ)) := by
    calc
      s (k + d) =
          ∑ i : Fin d, (weights i * roots i ^ k) *
            (∑ j : Fin d, c j * roots i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add, hroots i, mul_assoc]
      _ = ∑ j : Fin d, c j * s (k + (j : ℕ)) := by
        simp only [s, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
  have hmoment (n : ℕ) : s n = m n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < d
      · exact (hinitial ⟨n, hn⟩).symm
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + d := ⟨n - d, by omega⟩
        rw [hsrec, hrec]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih (k + (j : ℕ)) (Nat.add_lt_add_left j.isLt k)]
  let atom (i : Fin d) : Measure ℝ := ENNReal.ofReal (weights i) • Measure.dirac (roots i)
  have (i : Fin d) : IsFiniteMeasure (atom i) :=
    (Measure.dirac (roots i)).smul_finite ENNReal.ofReal_ne_top
  refine ⟨∑ i : Fin d, atom i, inferInstance, fun k => ⟨?_, ?_⟩⟩
  · exact integrable_finsetSum_measure.mpr fun i _ =>
      integrable_weightedDirac (fun x => x ^ k) (weights i) (roots i)
  · rw [integral_finsetSum_measure (fun i _ =>
      integrable_weightedDirac (fun x => x ^ k) (weights i) (roots i)), ← hmoment k]
    exact Finset.sum_congr rfl fun i _ =>
      integral_weightedDirac (fun x => x ^ k) (hweights i) (roots i)
