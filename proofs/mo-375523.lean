import OMAStatements.S_mo_375523

open scoped InnerProductSpace
open OMA.S_mo_375523

private theorem inner_eq_of_directionForm (T : E ≃ₗ[ℝ] E) (hd : T.det = 1)
    (h : ∀ x : E, x ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∀ u v : E,
      directionForm T x u v = c * directionForm (LinearEquiv.refl ℝ E) x u v) :
    ∀ u v : E, ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let L : E →ₗ[ℝ] E := T.toLinearMap
  let S : E →ₗ[ℝ] E := L.adjoint.comp L
  have hS : S.IsSymmetric := L.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  let b := hS.eigenvectorBasis hn
  let μ := hS.eigenvalues hn
  have hEigen (i : Fin 3) : S (b i) = μ i • b i := hS.apply_eigenvectorBasis hn i
  have hGram (u v : E) : ⟪T u, T v⟫_ℝ = ⟪S u, v⟫_ℝ :=
    (L.adjoint_inner_left v (L u)).symm
  have hdiag (i : Fin 3) : ⟪T (b i), T (b i)⟫_ℝ = μ i := by
    rw [hGram, hEigen, real_inner_smul_left, b.inner_eq_one, mul_one]
  have hoff {i j : Fin 3} (hij : i ≠ j) : ⟪T (b i), T (b j)⟫_ℝ = 0 := by
    rw [hGram, hEigen, real_inner_smul_left, b.inner_eq_zero hij, mul_zero]
  -- At the ray of a basis vector, the two transverse eigenvalues have the same scale.
  have compare {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) : μ i = μ j := by
    obtain ⟨c, _, hc⟩ := h (b k) (b.toBasis.ne_zero k)
    have scale (l : Fin 3) (hkl : k ≠ l) : μ l = c := by
      simpa only [directionForm, hdiag, hoff hkl, LinearEquiv.refl_apply,
        b.inner_eq_one, b.inner_eq_zero hkl, mul_zero, zero_div, sub_zero, mul_one]
        using hc (b l) (b l)
    exact (scale i hki).trans (scale j hkj).symm
  have h01 : μ 0 = μ 1 := compare (k := 2) (by decide) (by decide)
  have h02 : μ 0 = μ 2 := compare (k := 1) (by decide) (by decide)
  have hμ (i : Fin 3) : μ i = μ 0 := by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
  have hscalar : S = μ 0 • (LinearMap.id : E →ₗ[ℝ] E) := by
    apply b.toBasis.ext
    intro i
    change S (b i) = μ 0 • b i
    rw [hEigen, hμ]
  have hdetL : LinearMap.det L = 1 := by
    simpa only [LinearEquiv.coe_det, Units.val_one, L] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hd
  have hdetAdj : LinearMap.det L.adjoint = LinearMap.det L := by
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
  have hdetS : LinearMap.det S = 1 := by
    rw [show S = L.adjoint.comp L from rfl, LinearMap.det_comp, hdetAdj, hdetL, mul_one]
  have hpow : μ 0 ^ 3 = 1 := by
    simpa only [hscalar, LinearMap.det_smul, hn, LinearMap.det_id, mul_one] using hdetS
  have hpos : 0 < μ 0 := by
    rw [← hdiag]
    exact real_inner_self_pos.mpr (T.map_ne_zero_iff.mpr (b.toBasis.ne_zero 0))
  have hone : μ 0 = 1 :=
    (pow_left_inj₀ hpos.le zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp (by simpa using hpow)
  intro u v
  simp [hGram, hscalar, hone]

theorem OMA.solution : type_of% @OMA.S_mo_375523.main := by
  intro A B hA hB
  constructor
  · intro h
    let T := B.trans A.symm
    have hd : T.det = 1 := by simp [T, hA, hB]
    apply inner_eq_of_directionForm T hd
    intro x hx
    obtain ⟨c, hc, heq⟩ := h (B x) (B.map_ne_zero_iff.mpr hx)
    refine ⟨c, hc, ?_⟩
    intro u v
    simpa [directionForm, T] using heq (B u) (B v)
  · intro h x _
    have h' (u v : E) : ⟪A.symm u, A.symm v⟫_ℝ = ⟪B.symm u, B.symm v⟫_ℝ := by
      simpa only [LinearEquiv.apply_symm_apply] using h (B.symm u) (B.symm v)
    exact ⟨1, zero_lt_one, fun u v => by simp only [directionForm, h', one_mul]⟩
