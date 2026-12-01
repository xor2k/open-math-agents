import OMAStatements.S_mo_88799

open scoped BigOperators
open MeasureTheory

/-- The integrals of products of barycentric coordinates are the entries of
  the moment form on affine functions. -/
theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have interpolate (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ) :
      h x = ∑ i, b.coord i x * h (b i) := by
    calc
      h x = h (Finset.univ.affineCombination ℝ b (fun i => b.coord i x)) := by
        rw [b.affineCombination_coord_eq_self]
      _ = _ := by
        rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
          Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
        rfl
  let term (i j : Fin 3) (x : ℝ × ℝ) :=
    (f (b i) * g (b j)) * (b.coord i x * b.coord j x)
  have integrableTerm (i j : Fin 3) : IntegrableOn (term i j) P := by
    have hcont := (b.coord i).continuous_of_finiteDimensional.mul
      (b.coord j).continuous_of_finiteDimensional
    exact (hcont.continuousOn.integrableOn_compact hP).const_mul _
  have expand (x : ℝ × ℝ) : f x * g x = ∑ i, ∑ j, term i j x := by
    rw [interpolate f x, interpolate g x, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp [term]
      ring
  calc
    (∫ x in P, f x * g x) = ∫ x in P, ∑ i, ∑ j, term i j x :=
      integral_congr_ae (Filter.Eventually.of_forall expand)
    -- adapted from `aal` in proofs/Mills.exists_least.lean
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        (f (b i) * g (b j)) * (∫ x in P, b.coord i x * b.coord j x) := by
      rw [integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => integrableTerm i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => integrableTerm i j)]
      simp_rw [term, integral_const_mul]
