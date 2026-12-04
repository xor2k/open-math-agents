import OMAStatements.S_mo_404604

open OMA.S_mo_404604

lemma factor404604 {V W U : Type*}
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U]
    (X : V →ₗ[ℝ] W) (Y : V →ₗ[ℝ] U) (h : X.ker ≤ Y.ker) :
    ∃ A : W →ₗ[ℝ] U, A.comp X = Y := by
  classical
  have heq (v v' : V) (hv : X v = X v') : Y v = Y v' := by
    have hz : v - v' ∈ X.ker := by
      rw [LinearMap.mem_ker, map_sub, hv, sub_self]
    have hy := LinearMap.mem_ker.mp (h hz)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hy)
  have hex (w : LinearMap.range X) : ∃ v, X v = (w : W) := w.property
  choose pre hpre using hex
  let B : LinearMap.range X →ₗ[ℝ] U :=
    { toFun := fun w => Y (pre w)
      map_add' := by
        intro u v
        rw [← map_add]
        apply heq
        simp only [map_add, hpre] <;> rfl
      map_smul' := by
        intro c u
        change Y (pre (c • u)) = c • Y (pre u)
        rw [← map_smul]
        apply heq
        simp only [map_smul, hpre] <;> rfl }
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range X)
  let R := (LinearMap.range X).projectionOnto q hq
  have hR (w : LinearMap.range X) : R (w : W) = w := by
    simp [R]
  refine ⟨B.comp R, ?_⟩
  apply LinearMap.ext
  intro v
  let w : LinearMap.range X := ⟨X v, ⟨v, rfl⟩⟩
  change Y (pre (R (w : W))) = Y v
  rw [hR]
  exact heq _ _ (hpre w)

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  classical
  intro n m z X Y
  have fit_comp (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (h : ∀ i : Fin m, A (z i.castSucc) = z i.succ) :
      A.comp X = Y := by
    apply LinearMap.ext
    intro v
    simp [X, Y, LinearMap.sum_apply, map_sum, h]
  constructor
  · constructor
    · rintro ⟨A, hA⟩ v hv
      have he := DFunLike.congr_fun (fit_comp A hA) v
      exact LinearMap.mem_ker.mpr (by simpa [LinearMap.mem_ker.mp hv] using he.symm)
    · intro h
      obtain ⟨A, hA⟩ := factor404604 X Y h
      refine ⟨A, fun i => ?_⟩
      have he := DFunLike.congr_fun hA (Pi.single i (1 : ℝ))
      simpa [X, Y, LinearMap.sum_apply, Pi.single_apply] using he
  · intro A P G hA hX hP hnorm
    have hYG : Y.comp G = A.comp P := by
      rw [← fit_comp A hA, LinearMap.comp_assoc, hX]
    refine ⟨hYG, fun ε _ => ?_⟩
    simp only [hYG, LinearMap.comp_apply, ← map_sub]
    constructor
    · intro h u hu
      simpa [LinearMap.mem_ker.mp hu] using h u
    · intro h u
      have hker : u - P u ∈ P.ker := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub]
        have he := DFunLike.congr_fun hP u
        exact sub_eq_zero.mpr he.symm
      exact (h (u - P u) hker).trans (mul_le_mul_of_nonneg_left (hnorm u) ‹0 ≤ ε›)
