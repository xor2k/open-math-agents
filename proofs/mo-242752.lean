import OMAStatements.S_mo_242752

open OMA.S_mo_242752

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let e := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let v : ι → EuclideanSpace ℝ P := e ∘ indicatorVector ∘ A
  have hGram : Matrix.gram ℝ v = (Int.castRingHom ℝ).mapMatrix (intersectionMatrix A) := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply]
    change (∑ p : P, inner ℝ (indicatorVector (A i) p) (indicatorVector (A j) p)) =
      (((A i ∩ A j).card : ℤ) : ℝ)
    rw [Int.cast_natCast]
    calc
      _ = ∑ p : P, if p ∈ A i ∩ A j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hi : p ∈ A i <;> by_cases hj : p ∈ A j <;>
          simp [indicatorVector, Finset.mem_inter, hi, hj]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp
  have hCast : (Int.castRingHom ℝ) (intersectionMatrix A).det = (Matrix.gram ℝ v).det := by
    rw [RingHom.map_det, hGram]
  have hInd : LinearIndependent ℝ v ↔ LinearIndependent ℝ (indicatorVector ∘ A) :=
    e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot_of_injective e.injective)
  rw [← hInd, ← Matrix.det_gram_ne_zero_iff_linearIndependent, ← hCast]
  exact not_congr (map_eq_zero_iff _ (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ)))
