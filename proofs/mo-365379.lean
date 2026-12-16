import OMAStatements.S_mo_365379

namespace OMA.S_mo_365379.Solution

open Matrix Polynomial

private noncomputable def polyMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ[X] :=
  Matrix.of fun i j => (1 - X) * C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) + X * C (A i j)

private def affineMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (1 - z) * (1 : Matrix (Fin n) (Fin n) ℂ) i j + z * A i j

private lemma eval_polyMatrix_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (polyMatrix A).det.eval z = (affineMatrix A z).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyMatrix, affineMatrix, Matrix.of_apply,
    Polynomial.coe_evalRingHom, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]

private lemma affineMatrix_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    affineMatrix A 0 = 1 := by
  ext i j
  simp [affineMatrix]

private lemma affineMatrix_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    affineMatrix A 1 = A := by
  ext i j
  simp [affineMatrix]

private lemma continuous_affineMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (affineMatrix A) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  dsimp [affineMatrix]
  fun_prop

private lemma exists_path_avoiding_finset (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S) :
    ∃ γ : Path (0 : ℂ) 1, ∀ t : unitInterval, γ t ∉ S := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hc := S.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank hr
  exact hc.joinedIn (x := 0) h0 (y := 1) h1

private lemma exists_path_to_one {n : ℕ} (x : MatUnit ℂ n) :
    Nonempty (Path x ⟨1, isUnit_one⟩) := by
  classical
  let P : ℂ[X] := (polyMatrix x.val).det
  have hP0 : P.eval 0 ≠ 0 := by
    simp [P, eval_polyMatrix_det, affineMatrix_zero]
  have hP1 : P.eval 1 ≠ 0 := by
    rw [eval_polyMatrix_det, affineMatrix_one]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.property).ne_zero
  have hPne : P ≠ 0 := fun h => hP0 (by simp [h])
  let S : Finset ℂ := P.roots.toFinset
  have h0 : (0 : ℂ) ∉ S := by
    simp [S, Polynomial.mem_roots hPne, hP0]
  have h1 : (1 : ℂ) ∉ S := by
    simp [S, Polynomial.mem_roots hPne, hP1]
  obtain ⟨γ, hγ⟩ := exists_path_avoiding_finset S h0 h1
  have hunit : ∀ t : unitInterval, IsUnit (affineMatrix x.val (γ t)) := by
    intro t
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← eval_polyMatrix_det]
    intro hev
    exact hγ t (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hev))
  let p : Path (⟨1, isUnit_one⟩ : MatUnit ℂ n) x :=
    { toFun := fun t => ⟨affineMatrix x.val (γ t), hunit t⟩
      continuous_toFun := ((continuous_affineMatrix x.val).comp γ.continuous).subtype_mk hunit
      source' := by
        apply Subtype.ext
        simp [affineMatrix_zero]
      target' := by
        apply Subtype.ext
        simp [affineMatrix_one] }
  exact ⟨p.symm⟩

private lemma classOf_complex_eq_zero (y : Generator ℂ) : classOf y = 0 := by
  rcases y with ⟨n, x⟩
  obtain ⟨p⟩ := exists_path_to_one x
  have h1 : FreeAbelianGroup.of ⟨n, x⟩ - FreeAbelianGroup.of ⟨n, ⟨1, isUnit_one⟩⟩ ∈ relations ℂ :=
    AddSubgroup.subset_closure (K11Relation.homotopy x ⟨1, isUnit_one⟩ p)
  have h2 : FreeAbelianGroup.of ⟨n, ⟨1, isUnit_one⟩⟩ ∈ relations ℂ :=
    AddSubgroup.subset_closure (K11Relation.identity n)
  have h3 : FreeAbelianGroup.of ⟨n, x⟩ ∈ relations ℂ := by
    simpa only [sub_add_cancel] using (relations ℂ).add_mem h1 h2
  exact (QuotientAddGroup.eq_zero_iff _).mpr h3

end OMA.S_mo_365379.Solution

theorem OMA.solution : type_of% @OMA.S_mo_365379.main := by
  intro A _
  refine ⟨0, fun x => ?_, ?_⟩
  · simpa using (OMA.S_mo_365379.Solution.classOf_complex_eq_zero _).symm
  · ext x
    simp
