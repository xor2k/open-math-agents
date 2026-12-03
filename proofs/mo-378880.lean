import OMAStatements.S_mo_378880

namespace OMA.P_mo_378880

open OMA.S_mo_378880
open scoped BigOperators

/-- The simplex in inequality form, as used in Moritz Firsching's answer
at https://mathoverflow.net/a/378959. -/
private def orderedTriples : Set (Fin 3 → ℝ) :=
  {x | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

private theorem convex_orderedTriples : Convex ℝ orderedTriples := by
  rintro x ⟨hx0, hx01, hx12, hx2⟩ y ⟨hy0, hy01, hy12, hy2⟩ a b ha hb hab
  simp only [orderedTriples, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx0 ha) (mul_le_mul_of_nonneg_left hy0 hb)
    linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left hx01 ha) (mul_le_mul_of_nonneg_left hy01 hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left hx12 ha) (mul_le_mul_of_nonneg_left hy12 hb)
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
    linarith

private theorem hull_vert : convexHull ℝ (Set.range vert) = orderedTriples := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_orderedTriples
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [orderedTriples, vert]
  · rintro x ⟨hx0, hx01, hx12, hx2⟩
    -- Half the successive gaps give the barycentric weights.
    let w : Fin 4 → ℝ := ![(1 + x 0) / 2, (x 1 - x 0) / 2, (x 2 - x 1) / 2, (1 - x 2) / 2]
    refine mem_convexHull_of_exists_fintype w vert ?_ ?_ (fun i => ⟨i, rfl⟩) ?_
    · intro i
      fin_cases i <;> norm_num [w] <;> linarith
    · norm_num [w, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
      ring
    · funext i
      have hverts : vert = ![![1, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![-1, -1, -1]] := by
        funext j k
        fin_cases j <;> fin_cases k <;> rfl
      rw [hverts]
      fin_cases i <;>
        norm_num [w, Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_two, Matrix.cons_val_three] <;>
        ring!

private theorem convex_midway : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
  intro x hx y hy a b _ _ _
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  linear_combination a * hx + b * hy

end OMA.P_mo_378880

open OMA.S_mo_378880 OMA.P_mo_378880 in
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  let points : Fin 4 → Fin 3 → ℝ :=
    ![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]]
  have hpoints : Set.range points =
      {![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} := by
    simp only [points, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [P2, hull_vert, ← hpoints]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨⟨hx0, hx01, hx12, hx2⟩, hsum⟩ := hx
    change x 0 + x 1 + x 2 = 0 at hsum
    -- The sign of the middle coordinate selects a triangle along the diagonal.
    let w : Fin 4 → ℝ := if 0 ≤ x 1
      then ![x 2 - x 1, 2 * x 1, 0, 1 + x 0]
      else ![x 1 - x 0, 0, -2 * x 1, 1 - x 2]
    refine mem_convexHull_of_exists_fintype w points ?_ ?_ (fun i => ⟨i, rfl⟩) ?_
    · intro i
      by_cases hx1 : 0 ≤ x 1 <;> fin_cases i <;> norm_num [w, hx1] <;> linarith
    · by_cases hx1 : 0 ≤ x 1 <;>
        norm_num [w, hx1, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        linarith
    · funext i
      by_cases hx1 : 0 ≤ x 1 <;> fin_cases i <;>
        norm_num [w, hx1, points, Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        linarith!
  · apply convexHull_min _ (convex_orderedTriples.inter convex_midway)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [points, orderedTriples, Matrix.cons_val_two]
