import OMAStatements.S_mo_110972

open scoped BigOperators ENNReal
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  classical
  intro X _ N A _ hcover hwitness
  choose ν hprob hatom htest using hwitness
  let w (i : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (i + 1)
  have hw (i : ℕ) : w i ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))
  let μ : Measure X := Measure.sum (fun i => w i • ν i)
  have hzero (E : Set X) : μ E = 0 ↔ ∀ i, ν i E = 0 := by
    simp [μ, Measure.smul_apply, smul_eq_mul, hw]
  refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, fun i => (hprob i).measure_univ, mul_one]
    change (∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1)) = 1
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · intro E hE hpos
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hzero E).2 hpos)
    obtain ⟨F, hFE, hF, hFpos, hdiff⟩ := hatom i E hE hi
    exact ⟨F, hFE, hF, fun h => hFpos ((hzero F).1 h i),
      fun h => hdiff ((hzero (E \ F)).1 h i)⟩
  · intro E hE hzeroE
    by_contra hEN
    obtain ⟨i, hi⟩ := hcover E hE hEN
    exact htest i (measure_mono_null hi ((hzero E).1 hzeroE i))
