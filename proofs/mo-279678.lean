import OMAStatements.S_mo_279678
import Mathlib

open OMA.S_mo_279678

theorem OMA.solution : type_of% @OMA.S_mo_279678.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Nonnegativity and deck-shift invariance of zSpread
    intro S hS k
    have hnn : 0 ≤ zSpread S hS := by
      unfold zSpread; linarith [Finset.min'_le S (S.max' hS) (Finset.max'_mem S hS)]
    have hmax : (S.image (fun n => n + k)).max' (hS.image _) = S.max' hS + k := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          linarith [Finset.le_max' S a ha]
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun n : ℤ => n + k) (Finset.max'_mem S hS))
    have hmin : (S.image (fun n => n + k)).min' (hS.image _) = S.min' hS + k := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun n : ℤ => n + k) (Finset.min'_mem S hS))
      · exact Finset.le_min' _ _ _ fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          linarith [Finset.min'_le S a ha]
    exact ⟨hnn, by unfold zSpread; rw [hmax, hmin]; ring⟩
  · -- (2) Subadditivity under Minkowski sum inclusion
    intro A B C hA hB hC hsub
    have hmax : C.max' hC ≤ A.max' hA + B.max' hB := by
      obtain ⟨a, ha, b, hb, heq⟩ := hsub (C.max' hC) (Finset.max'_mem C hC)
      linarith [Finset.le_max' A a ha, Finset.le_max' B b hb]
    have hmin : A.min' hA + B.min' hB ≤ C.min' hC := by
      obtain ⟨a, ha, b, hb, heq⟩ := hsub (C.min' hC) (Finset.min'_mem C hC)
      linarith [Finset.min'_le A a ha, Finset.min'_le B b hb]
    unfold zSpread; linarith
  · -- (3) Fekete subadditive limit theorem
    intro N hnn hsub
    have hs : Subadditive N := hsub
    have hbdd : BddBelow (Set.range fun n : ℕ => N n / (n : ℝ)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg n)⟩
    have hlim : Filter.Tendsto (fun p : ℕ => N p / (p : ℝ)) Filter.atTop (nhds hs.lim) :=
      hs.tendsto_lim hbdd
    have hL_nn : 0 ≤ hs.lim :=
      ge_of_tendsto hlim ((Filter.eventually_ge_atTop 0).mono fun p _ => div_nonneg (hnn p) (Nat.cast_nonneg p))
    exact ⟨hs.lim, hL_nn, hlim, fun p hp => hs.lim_le_div hbdd hp.ne'⟩
  · -- (4) Concrete Anosov cat map matrix witness [[2, 1], [1, 1]]
    dsimp only
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hdet : (Matrix.of ![![(2 : ℤ), 1], ![1, 1]]).det = 1 := by
      rw [Matrix.det_fin_two]; norm_num
    have htr : (Matrix.of ![![(2 : ℤ), 1], ![1, 1]]).trace = 3 := by
      rw [Matrix.trace, Fin.sum_univ_two]; norm_num
    have hgt1 : 1 < (3 + Real.sqrt 5) / 2 := by linarith [Real.sqrt_nonneg 5]
    have hchar : ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0 := by nlinarith
    exact ⟨hdet, htr, hgt1, hchar⟩
