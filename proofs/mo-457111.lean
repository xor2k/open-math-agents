import OMAStatements.S_mo_457111

open scoped Matrix.Norms.L2Operator InnerProductSpace Pointwise

namespace MO457111Proof

private lemma inner_eq_sum_ofLp {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma norm_sq_sum_smul_orthonormal {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℝ) :
    ‖∑ k : Fin n, c k • b k‖ ^ 2 = ∑ k : Fin n, (c k) ^ 2 := by
  have h1 : ∀ i : Fin n, (b.repr (∑ k : Fin n, c k • b k)).ofLp i = c i := by
    intro i
    rw [OrthonormalBasis.repr_apply_apply, inner_sum]
    have hterm : ∀ k : Fin n, ⟪b i, c k • b k⟫_ℝ = if i = k then c k else 0 := fun k => by
      rw [inner_smul_right]
      by_cases hik : i = k
      · subst hik
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
        simp
      · rw [b.orthonormal.2 hik]
        simp [hik]
    simp [hterm]
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i, Real.norm_eq_abs, sq_abs]

private lemma l2_opNorm_le_of_eigenvectors {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ k, B.toEuclideanLin (b k) = μ k • b k)
    (hμ : ∀ k, |μ k| ≤ R) : ‖B‖ ≤ R := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x => ?_
  have hx : x = ∑ k : Fin n, ⟪b k, x⟫_ℝ • b k := (b.sum_repr' x).symm
  have hBx : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B x =
      ∑ k : Fin n, (μ k * ⟪b k, x⟫_ℝ) • b k := by
    change B.toEuclideanLin x = _
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hB, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have hnorm_sq : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B x‖ ^ 2 ≤
      (R * ‖x‖) ^ 2 := by
    rw [hBx, norm_sq_sum_smul_orthonormal]
    have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin n, ⟪b k, x⟫_ℝ ^ 2 := by
      conv_lhs => rw [hx]
      exact norm_sq_sum_smul_orthonormal b (fun k => ⟪b k, x⟫_ℝ)
    rw [mul_pow, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : (μ k) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (μ k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hμ k) 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B x),
    mul_nonneg hR (norm_nonneg x)]

private lemma abs_eigenvalue_sub_le_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (k : Fin n) :
    |hA.eigenvalues k - c| ≤ ‖A - Matrix.diagonal (fun _ => c)‖ := by
  let b := hA.eigenvectorBasis
  have hmul : (A - Matrix.diagonal (fun _ => c)).toEuclideanLin (b k) =
      (hA.eigenvalues k - c) • b k := by
    apply WithLp.ofLp_injective
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec, hA.mulVec_eigenvectorBasis k]
    ext i
    simp [sub_smul, b]
  have hle := ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - Matrix.diagonal (fun _ => c)))
    (b k)
  change ‖(A - Matrix.diagonal (fun _ => c)).toEuclideanLin (b k)‖ ≤
    ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - Matrix.diagonal (fun _ => c))‖ *
      ‖b k‖ at hle
  rw [hmul, norm_smul, Real.norm_eq_abs, b.orthonormal.1 k, mul_one, ← Matrix.l2_opNorm_def] at hle
  simpa using hle

private lemma norm_submatrix_perm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ‖M.submatrix σ σ‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => x.ofLp (σ⁻¹ i))
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Fintype.sum_equiv σ⁻¹ _ _ fun i => ?_
      simp [y]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hMy_norm : ‖(M.submatrix σ σ).toEuclideanLin x‖ = ‖M.toEuclideanLin y‖ := by
    have hsq : ‖(M.submatrix σ σ).toEuclideanLin x‖ ^ 2 = ‖M.toEuclideanLin y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, y]
      have hsum : (∑ j : Fin n, M (σ i) (σ j) * x.ofLp j) =
          ∑ j : Fin n, M (σ i) j * x.ofLp (σ⁻¹ j) := by
        refine Fintype.sum_equiv σ _ _ fun j => ?_
        simp
      rw [hsum]
    nlinarith [norm_nonneg ((M.submatrix σ σ).toEuclideanLin x), norm_nonneg (M.toEuclideanLin y)]
  change ‖(M.submatrix σ σ).toEuclideanLin x‖ ≤
    ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M‖ * ‖x‖
  rw [hMy_norm, ← hy_norm]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) y

private lemma norm_submatrix_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ‖M.submatrix σ σ‖ = ‖M‖ := by
  refine le_antisymm (norm_submatrix_perm_le M σ) ?_
  have h := norm_submatrix_perm_le (M.submatrix σ σ) (σ⁻¹ : Equiv.Perm (Fin n))
  have heq : (M.submatrix σ σ).submatrix (σ⁻¹ : Equiv.Perm (Fin n)) (σ⁻¹ : Equiv.Perm (Fin n)) = M := by
    ext i j
    simp [Matrix.submatrix_apply]
  rwa [heq] at h

private lemma hermitian_entry_eq_sum {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (i j : Fin n) :
    Z i j = ∑ k : Fin n, hZ.eigenvalues k * (hZ.eigenvectorBasis k).ofLp i *
      (hZ.eigenvectorBasis k).ofLp j := by
  let b := hZ.eigenvectorBasis
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ej = ∑ k : Fin n, ⟪b k, ej⟫_ℝ • b k := (b.sum_repr' ej).symm
  have hZej_i : (Z.toEuclideanLin ej).ofLp i = Z i j := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    simp only [ej, EuclideanSpace.single, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h_inner : ∀ k, ⟪b k, ej⟫_ℝ = (b k).ofLp j := fun k => by
    simp [ej, EuclideanSpace.inner_single_right]
  rw [← hZej_i]
  conv_lhs => rw [hej]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, h_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hbk : (Z.toEuclideanLin (b k)).ofLp i = hZ.eigenvalues k * (b k).ofLp i := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hZ.mulVec_eigenvectorBasis k]
    simp [b]
  rw [hbk]
  ring

private lemma diagonalDistance_eq_spectralDiameter_div_two {n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    (hT : OMA.S_mo_457111.TransitiveSymmetry A) :
    OMA.S_mo_457111.diagonalDistance A = OMA.S_mo_457111.spectralDiameter h / 2 := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S : Set ℝ := Set.range h.eigenvalues
  have hSfin : S.Finite := Set.finite_range _
  have hSne : S.Nonempty := Set.range_nonempty _
  rcases Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty with
    ⟨k_max, _, hk_max_ge⟩
  rcases Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty with
    ⟨k_min, _, hk_min_le⟩
  let M : ℝ := sSup S
  let m : ℝ := sInf S
  have hk_max : h.eigenvalues k_max = M := by
    refine le_antisymm (le_csSup hSfin.bddAbove ⟨k_max, rfl⟩) (csSup_le hSne ?_)
    rintro _ ⟨k, rfl⟩
    exact hk_max_ge k (Finset.mem_univ k)
  have hk_min : h.eigenvalues k_min = m := by
    refine le_antisymm (le_csInf hSne ?_) (csInf_le hSfin.bddBelow ⟨k_min, rfl⟩)
    rintro _ ⟨k, rfl⟩
    exact hk_min_le k (Finset.mem_univ k)
  have h_bounds : ∀ k, m ≤ h.eigenvalues k ∧ h.eigenvalues k ≤ M := fun k =>
    ⟨csInf_le hSfin.bddBelow ⟨k, rfl⟩, le_csSup hSfin.bddAbove ⟨k, rfl⟩⟩
  have h_upper : OMA.S_mo_457111.diagonalDistance A ≤ (M - m) / 2 := by
    let c : ℝ := (M + m) / 2
    have hmM : m ≤ M := by linarith [h_bounds k_min]
    have hnorm : ‖A - Matrix.diagonal (fun _ => c)‖ ≤ (M - m) / 2 := by
      refine l2_opNorm_le_of_eigenvectors (A - Matrix.diagonal (fun _ => c))
        h.eigenvectorBasis (fun k => h.eigenvalues k - c) (by linarith) ?_ ?_
      · intro k
        apply WithLp.ofLp_injective
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec, h.mulVec_eigenvectorBasis k]
        ext i
        simp [sub_smul]
      · intro k
        have ⟨h1, h2⟩ := h_bounds k
        rw [abs_le]
        dsimp [c]
        constructor <;> linarith
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨fun _ => c, rfl⟩) hnorm
    rintro _ ⟨d, rfl⟩
    exact norm_nonneg _
  have h_lower : (M - m) / 2 ≤ OMA.S_mo_457111.diagonalDistance A := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨d, rfl⟩
    let G : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ => ∀ u v : Fin n, A (σ u) (σ v) = A u v)
    have h1G : (1 : Equiv.Perm (Fin n)) ∈ G := by simp [G]
    have hGpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1G⟩)
    have hG_mul : ∀ {σ τ : Equiv.Perm (Fin n)}, σ ∈ G → τ ∈ G → σ * τ ∈ G := by
      intro σ τ hσ hτ
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ ⊢
      intro u v
      simp only [Equiv.Perm.mul_apply]
      rw [hσ, hτ]
    have hsum_eq : ∀ i j : Fin n, ∑ σ ∈ G, d (σ j) = ∑ σ ∈ G, d (σ i) := by
      intro i j
      rcases hT i j with ⟨τ, hτi, hτA⟩
      have hτG : τ ∈ G := by simpa [G] using hτA
      refine Finset.sum_bij (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
      · intro σ hσ
        exact hG_mul hσ hτG
      · intro σ₁ _ σ₂ _ h_eq
        exact mul_right_cancel h_eq
      · intro σ hσ
        refine ⟨σ * τ⁻¹, ?_, by simp⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτG ⊢
        intro u v
        simp only [Equiv.Perm.mul_apply]
        rw [hσ]
        have := hτG (τ⁻¹ u) (τ⁻¹ v)
        simpa using this.symm
      · intro σ _
        simp [Equiv.Perm.mul_apply, hτi]
    let i0 : Fin n := ⟨0, by omega⟩
    let c : ℝ := (G.card : ℝ)⁻¹ * ∑ σ ∈ G, d (σ i0)
    have hc_avg : ∀ i : Fin n, (G.card : ℝ)⁻¹ * ∑ σ ∈ G, d (σ i) = c := fun i => by
      simp only [c, hsum_eq i i0]
    have hmat_avg : A - Matrix.diagonal (fun _ => c) =
        (G.card : ℝ)⁻¹ • ∑ σ ∈ G, (A - Matrix.diagonal (d ∘ σ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Function.comp_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul, hc_avg i]
      · simp only [hij, ↓reduceIte, sub_zero, Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul]
    have hnorm_avg : ‖A - Matrix.diagonal (fun _ => c)‖ ≤ ‖A - Matrix.diagonal d‖ := by
      rw [hmat_avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
      have hterm : ∀ σ ∈ G, ‖A - Matrix.diagonal (d ∘ σ)‖ = ‖A - Matrix.diagonal d‖ := by
        intro σ hσ
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hsub : (A - Matrix.diagonal d).submatrix σ σ = A - Matrix.diagonal (d ∘ σ) := by
          ext u v
          simp [Matrix.submatrix_apply, Matrix.diagonal_apply, hσ u v, σ.injective.eq_iff]
        rw [← hsub, norm_submatrix_perm]
      calc (G.card : ℝ)⁻¹ * ‖∑ σ ∈ G, (A - Matrix.diagonal (d ∘ σ))‖
          ≤ (G.card : ℝ)⁻¹ * ∑ σ ∈ G, ‖A - Matrix.diagonal (d ∘ σ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hGpos.le)
        _ = (G.card : ℝ)⁻¹ * ∑ _σ ∈ G, ‖A - Matrix.diagonal d‖ := by
            congr 1
            exact Finset.sum_congr rfl hterm
        _ = ‖A - Matrix.diagonal d‖ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul]
    have hk1 := abs_eigenvalue_sub_le_norm h c k_max
    have hk2 := abs_eigenvalue_sub_le_norm h c k_min
    rw [hk_max] at hk1
    rw [hk_min] at hk2
    have hMm : M - m ≤ 2 * ‖A - Matrix.diagonal (fun _ => c)‖ := by
      have h1 : M - c ≤ ‖A - Matrix.diagonal (fun _ => c)‖ := (abs_le.mp hk1).2
      have h2 : c - m ≤ ‖A - Matrix.diagonal (fun _ => c)‖ := by linarith [(abs_le.mp hk2).1]
      linarith
    linarith
  exact le_antisymm h_upper h_lower

private lemma J0_diagonalDistance {n : ℕ} (hn : 1 < n) :
    OMA.S_mo_457111.diagonalDistance (fun i j : Fin n => if i = j then 0 else 1) = (n : ℝ) / 2 := by
  let J0 : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1
  have hJ0 : J0.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    simp only [J0, eq_comm]
  have hT : OMA.S_mo_457111.TransitiveSymmetry J0 := by
    intro i j
    refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun u v => ?_⟩
    simp [J0, (Equiv.swap i j).injective.eq_iff]
  rw [diagonalDistance_eq_spectralDiameter_div_two hn J0 hJ0 hT]
  let b := hJ0.eigenvectorBasis
  have heig_eq : ∀ k : Fin n, hJ0.eigenvalues k = (∑ i : Fin n, (b k).ofLp i) ^ 2 - 1 := by
    intro k
    have h1 : ⟪b k, J0.toEuclideanLin (b k)⟫_ℝ = hJ0.eigenvalues k := by
      have hbk : J0.toEuclideanLin (b k) = hJ0.eigenvalues k • b k := by
        apply WithLp.ofLp_injective
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hJ0.mulVec_eigenvectorBasis k]
        simp [b]
      rw [hbk, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k]
      ring
    have hnorm1 : ∑ i : Fin n, (b k).ofLp i ^ 2 = 1 := by
      have := b.orthonormal.1 k
      have hsq : ‖b k‖ ^ 2 = 1 := by rw [this]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have h2 : ⟪b k, J0.toEuclideanLin (b k)⟫_ℝ =
        (∑ i : Fin n, (b k).ofLp i) ^ 2 - ∑ i : Fin n, (b k).ofLp i ^ 2 := by
      rw [inner_eq_sum_ofLp, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      simp only [Matrix.mulVec, dotProduct, J0]
      have hrow : ∀ i : Fin n, (∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * (b k).ofLp j) =
          (∑ j : Fin n, (b k).ofLp j) - (b k).ofLp i := fun i => by
        have := Finset.add_sum_erase (s := Finset.univ) (f := fun j => (b k).ofLp j) (a := i) (Finset.mem_univ i)
        have hsplit : ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * (b k).ofLp j =
            ∑ j ∈ Finset.univ.erase i, (b k).ofLp j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hij]
        linarith
      simp_rw [hrow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
    linarith
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hSfin : (Set.range hJ0.eigenvalues).Finite := Set.finite_range _
  have hle : ∀ k : Fin n, hJ0.eigenvalues k ≤ (n : ℝ) - 1 := fun k => by
    rw [heig_eq k]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => (b k).ofLp i)
    have hnorm1 : ∑ i : Fin n, (b k).ofLp i ^ 2 = 1 := by
      have := b.orthonormal.1 k
      have hsq : ‖b k‖ ^ 2 = 1 := by rw [this]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp only [Finset.card_univ, Fintype.card_fin, hnorm1, mul_one] at hcs
    linarith
  have hge : ∀ k : Fin n, -1 ≤ hJ0.eigenvalues k := fun k => by
    rw [heig_eq k]
    linarith [sq_nonneg (∑ i : Fin n, (b k).ofLp i)]
  have hex_max : ∃ k : Fin n, hJ0.eigenvalues k = (n : ℝ) - 1 := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hv_ne : v ≠ 0 := by
      intro hv
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp ⟨0, by omega⟩) hv
      simp [v] at this
    have hv_eig : J0.toEuclideanLin v = ((n : ℝ) - 1) • v := by
      apply WithLp.ofLp_injective
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      ext i
      simp only [Matrix.mulVec, dotProduct, J0, v, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        mul_one]
      have hsum : (∑ j : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
        simp
      have hsplit : (∑ j : Fin n, if i = j then (0 : ℝ) else 1) =
          (∑ j : Fin n, (1 : ℝ)) - ∑ j : Fin n, if i = j then 1 else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hsplit, hsum]
      simp
    have hv_repr : v = ∑ k : Fin n, ⟪b k, v⟫_ℝ • b k := (b.sum_repr' v).symm
    have hex_k : ∃ k : Fin n, ⟪b k, v⟫_ℝ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hv_ne
      rw [hv_repr]
      simp [hnone]
    rcases hex_k with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hsym : ⟪b k, J0.toEuclideanLin v⟫_ℝ = ⟪J0.toEuclideanLin (b k), v⟫_ℝ := by
      rw [inner_eq_sum_ofLp, inner_eq_sum_ofLp]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : J0 i j = J0 j i := by simp [J0, eq_comm]
      rw [hij]
      ring
    have hbk : J0.toEuclideanLin (b k) = hJ0.eigenvalues k • b k := by
      apply WithLp.ofLp_injective
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hJ0.mulVec_eigenvectorBasis k]
      simp [b]
    rw [hv_eig, hbk, inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial] at hsym
    exact mul_right_cancel₀ hk hsym.symm
  have hex_min : ∃ k : Fin n, hJ0.eigenvalues k = -1 := by
    let w : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i => if i = ⟨0, by omega⟩ then 1 else if i = ⟨1, by omega⟩ then -1 else 0)
    have hw_ne : w ≠ 0 := by
      intro hw
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp ⟨0, by omega⟩) hw
      simp [w] at this
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hw_sum : ∑ j : Fin n, w.ofLp j = 0 := by
      simp only [w]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
      have h1mem : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          (if x = ⟨0, by omega⟩ then (1 : ℝ) else if x = ⟨1, by omega⟩ then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 := (Finset.mem_erase.mp hx).1
        have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx0, hx1]
      rw [hrest]
      simp [h01.symm]
    have hw_eig : J0.toEuclideanLin w = (-1 : ℝ) • w := by
      apply WithLp.ofLp_injective
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      ext i
      simp only [Matrix.mulVec, dotProduct, J0, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * w.ofLp j =
          (∑ j : Fin n, w.ofLp j) - w.ofLp i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h1 : (if i = i then (0 : ℝ) else 1) * w.ofLp i = 0 := by simp
        rw [h1, zero_add]
        have h2 : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else 1) * w.ofLp j =
            ∑ j ∈ Finset.univ.erase i, w.ofLp j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hij]
        rw [h2]
        have := Finset.add_sum_erase (s := Finset.univ) (f := fun j => w.ofLp j) (a := i) (Finset.mem_univ i)
        linarith
      rw [hsum, hw_sum]
      ring
    have hw_repr : w = ∑ k : Fin n, ⟪b k, w⟫_ℝ • b k := (b.sum_repr' w).symm
    have hex_k : ∃ k : Fin n, ⟪b k, w⟫_ℝ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hw_ne
      rw [hw_repr]
      simp [hnone]
    rcases hex_k with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hsym : ⟪b k, J0.toEuclideanLin w⟫_ℝ = ⟪J0.toEuclideanLin (b k), w⟫_ℝ := by
      rw [inner_eq_sum_ofLp, inner_eq_sum_ofLp]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : J0 i j = J0 j i := by simp [J0, eq_comm]
      rw [hij]
      ring
    have hbk : J0.toEuclideanLin (b k) = hJ0.eigenvalues k • b k := by
      apply WithLp.ofLp_injective
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hJ0.mulVec_eigenvectorBasis k]
      simp [b]
    rw [hw_eig, hbk, inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial] at hsym
    exact mul_right_cancel₀ hk hsym.symm
  have hSup : sSup (Set.range hJ0.eigenvalues) = (n : ℝ) - 1 := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup hSfin.bddAbove ?_)
    · rintro _ ⟨k, rfl⟩
      exact hle k
    · exact hex_max
  have hInf : sInf (Set.range hJ0.eigenvalues) = -1 := by
    refine le_antisymm (csInf_le hSfin.bddBelow ?_) (le_csInf (Set.range_nonempty _) ?_)
    · exact hex_min
    · rintro _ ⟨k, rfl⟩
      exact hge k
  simp only [OMA.S_mo_457111.spectralDiameter, hSup, hInf]
  ring

private lemma elem_sub_abs_le {r a b : ℝ} (hr : 0 < r) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |a - b| ≤ r - a * b / r := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hmul : |a - b| * r ≤ r * r - a * b := by
    rw [abs_sub_comm]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      nlinarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      nlinarith
  have hdiv : |a - b| ≤ (r * r - a * b) / r := (le_div_iff₀ hr).mpr hmul
  have heq : (r * r - a * b) / r = r - a * b / r := by
    field_simp [hr.ne']
  linarith

private lemma sum_abs_le_half_n_mul_traceNorm {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (hdiag : ∀ i : Fin n, Z i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, |Z i j| ≤ (n : ℝ) / 2 * ∑ k : Fin n, |hZ.eigenvalues k| := by
  let u : Fin n → Fin n → ℝ := fun k i => (hZ.eigenvectorBasis k).ofLp i
  let c : Fin n → ℝ := fun k => max (hZ.eigenvalues k) 0
  let d : Fin n → ℝ := fun k => max (-hZ.eigenvalues k) 0
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k => le_max_right _ _
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k => le_max_right _ _
  have hcd_sub : ∀ k, c k - d k = hZ.eigenvalues k := fun k => by
    simp only [c, d]
    rcases le_total 0 (hZ.eigenvalues k) with hk | hk
    · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), sub_zero]
    · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), zero_sub, neg_neg]
  have hcd_add : ∀ k, c k + d k = |hZ.eigenvalues k| := fun k => by
    simp only [c, d]
    rcases le_total 0 (hZ.eigenvalues k) with hk | hk
    · rw [abs_of_nonneg hk, max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), add_zero]
    · rw [abs_of_nonpos hk, max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), zero_add]
  let X : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, c k * u k i * u k j
  let Y : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, d k * u k i * u k j
  have hZXY : ∀ i j, Z i j = X i j - Y i j := fun i j => by
    rw [hermitian_entry_eq_sum hZ i j]
    simp only [X, Y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hcd_sub k]
    ring
  let p : Fin n → ℝ := fun i => X i i
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [mul_assoc]
    exact mul_nonneg (hc_nonneg k) (mul_self_nonneg _)
  have hp_eq_Y : ∀ i, Y i i = p i := fun i => by
    have h0 : Z i i = 0 := hdiag i
    linarith [hZXY i i]
  have hu_norm : ∀ k : Fin n, ∑ i : Fin n, u k i ^ 2 = 1 := fun k => by
    have h := hZ.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hZ.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simpa [u, Real.norm_eq_abs, sq_abs] using hsq
  have hsum_p_c : ∑ i : Fin n, p i = ∑ k : Fin n, c k := by
    simp only [p, X]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc ∑ i : Fin n, c k * u k i * u k i
        = ∑ i : Fin n, c k * (u k i ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = c k * ∑ i : Fin n, u k i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = c k := by rw [hu_norm k, mul_one]
  have hsum_p_d : ∑ i : Fin n, p i = ∑ k : Fin n, d k := by
    have : ∑ i : Fin n, Y i i = ∑ k : Fin n, d k := by
      simp only [Y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ i : Fin n, d k * u k i * u k i
          = ∑ i : Fin n, d k * (u k i ^ 2) := Finset.sum_congr rfl fun i _ => by ring
        _ = d k * ∑ i : Fin n, u k i ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = d k := by rw [hu_norm k, mul_one]
    simp_rw [← hp_eq_Y]
    exact this
  have hsum_p_trace : 2 * ∑ i : Fin n, p i = ∑ k : Fin n, |hZ.eigenvalues k| := by
    calc 2 * ∑ i : Fin n, p i
        = (∑ k : Fin n, c k) + (∑ k : Fin n, d k) := by linarith [hsum_p_c, hsum_p_d]
      _ = ∑ k : Fin n, (c k + d k) := (Finset.sum_add_distrib).symm
      _ = ∑ k : Fin n, |hZ.eigenvalues k| := Finset.sum_congr rfl fun k _ => hcd_add k
  have hX_cs : ∀ i j, |X i j| ≤ Real.sqrt (p i) * Real.sqrt (p j) := fun i j => by
    have hsq : X i j ^ 2 ≤ p i * p j := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun k => Real.sqrt (c k) * u k i) (fun k => Real.sqrt (c k) * u k j)
      have hL : ∑ k : Fin n, (Real.sqrt (c k) * u k i) * (Real.sqrt (c k) * u k j) = X i j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (Real.sqrt (c k) * u k i) * (Real.sqrt (c k) * u k j)
            = (Real.sqrt (c k) * Real.sqrt (c k)) * u k i * u k j := by ring
          _ = c k * u k i * u k j := by rw [Real.mul_self_sqrt (hc_nonneg k)]
      have hR1 : ∑ k : Fin n, (Real.sqrt (c k) * u k i) ^ 2 = p i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hc_nonneg k)]
        ring
      have hR2 : ∑ k : Fin n, (Real.sqrt (c k) * u k j) ^ 2 = p j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hc_nonneg k)]
        ring
      rwa [hL, hR1, hR2] at hcs
    have hrhs : (Real.sqrt (p i) * Real.sqrt (p j)) ^ 2 = p i * p j := by
      rw [mul_pow, Real.sq_sqrt (hp_nonneg i), Real.sq_sqrt (hp_nonneg j)]
    rw [← hrhs] at hsq
    nlinarith [abs_nonneg (X i j), mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (p j)),
      sq_abs (X i j)]
  have hY_cs : ∀ i j, |Y i j| ≤ Real.sqrt (p i) * Real.sqrt (p j) := fun i j => by
    have hsq : Y i j ^ 2 ≤ p i * p j := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun k => Real.sqrt (d k) * u k i) (fun k => Real.sqrt (d k) * u k j)
      have hL : ∑ k : Fin n, (Real.sqrt (d k) * u k i) * (Real.sqrt (d k) * u k j) = Y i j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (Real.sqrt (d k) * u k i) * (Real.sqrt (d k) * u k j)
            = (Real.sqrt (d k) * Real.sqrt (d k)) * u k i * u k j := by ring
          _ = d k * u k i * u k j := by rw [Real.mul_self_sqrt (hd_nonneg k)]
      have hR1 : ∑ k : Fin n, (Real.sqrt (d k) * u k i) ^ 2 = Y i i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hd_nonneg k)]
        ring
      have hR2 : ∑ k : Fin n, (Real.sqrt (d k) * u k j) ^ 2 = Y j j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hd_nonneg k)]
        ring
      rwa [hL, hR1, hR2, hp_eq_Y i, hp_eq_Y j] at hcs
    have hrhs : (Real.sqrt (p i) * Real.sqrt (p j)) ^ 2 = p i * p j := by
      rw [mul_pow, Real.sq_sqrt (hp_nonneg i), Real.sq_sqrt (hp_nonneg j)]
    rw [← hrhs] at hsq
    nlinarith [abs_nonneg (Y i j), mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (p j)),
      sq_abs (Y i j)]
  let t : Fin n → ℝ := fun i => if p i = 0 then 0 else (Real.sqrt (p i))⁻¹
  have hpoint : ∀ i j : Fin n,
      |Z i j| ≤ Real.sqrt (p i) * Real.sqrt (p j) - (t i * t j) * (X i j * Y i j) := by
    intro i j
    rw [hZXY i j]
    by_cases hi : p i = 0
    · have hX0 : X i j = 0 := by
        have := hX_cs i j
        rw [hi, Real.sqrt_zero, zero_mul] at this
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have hY0 : Y i j = 0 := by
        have := hY_cs i j
        rw [hi, Real.sqrt_zero, zero_mul] at this
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      simp [hi, hX0, hY0, t]
    · by_cases hj : p j = 0
      · have hX0 : X i j = 0 := by
          have := hX_cs i j
          rw [hj, Real.sqrt_zero, mul_zero] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have hY0 : Y i j = 0 := by
          have := hY_cs i j
          rw [hj, Real.sqrt_zero, mul_zero] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        simp [hj, hX0, hY0, t]
      · have hpi : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hi)
        have hpj : 0 < p j := lt_of_le_of_ne (hp_nonneg j) (Ne.symm hj)
        have hr : 0 < Real.sqrt (p i) * Real.sqrt (p j) :=
          mul_pos (Real.sqrt_pos.mpr hpi) (Real.sqrt_pos.mpr hpj)
        have hbound := elem_sub_abs_le hr (hX_cs i j) (hY_cs i j)
        have ht : t i * t j = (Real.sqrt (p i) * Real.sqrt (p j))⁻¹ := by
          simp only [t, hi, hj, ↓reduceIte]
          rw [mul_inv]
        rw [ht]
        linarith [show (Real.sqrt (p i) * Real.sqrt (p j))⁻¹ * (X i j * Y i j) =
          X i j * Y i j / (Real.sqrt (p i) * Real.sqrt (p j)) by ring]
  have hcross_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (t i * t j) * (X i j * Y i j) := by
    let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
      (c k * d l) * ((t i * u k i * u l i) * (t j * u k j * u l j))
    have hterm : ∀ i j : Fin n, (t i * t j) * (X i j * Y i j) = ∑ k : Fin n, ∑ l : Fin n, F i j k l := by
      intro i j
      dsimp only [X, Y]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [F]
      ring
    have hrhs : (∑ k : Fin n, ∑ l : Fin n, c k * d l * (∑ i : Fin n, t i * u k i * u l i) ^ 2) =
        ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, F i j k l := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [F]
      ring
    have hexpand : (∑ i : Fin n, ∑ j : Fin n, (t i * t j) * (X i j * Y i j)) =
        ∑ k : Fin n, ∑ l : Fin n, c k * d l * (∑ i : Fin n, t i * u k i * u l i) ^ 2 := by
      simp_rw [hterm]
      rw [hrhs]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, F i j k l
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, F i j k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, F i j k l := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, F i j k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, F i j k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hexpand]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    exact mul_nonneg (mul_nonneg (hc_nonneg k) (hd_nonneg l)) (sq_nonneg _)
  have hsqrt_sum : ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (p i) * Real.sqrt (p j) ≤
      (n : ℝ) * ∑ i : Fin n, p i := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (p i) * Real.sqrt (p j) =
        (∑ i : Fin n, Real.sqrt (p i)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => Real.sqrt (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have h2 : ∑ i : Fin n, Real.sqrt (p i) ^ 2 = ∑ i : Fin n, p i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp_nonneg i)
    rw [h2] at hcs
    linarith
  have hsub_sum : ∑ i : Fin n, ∑ j : Fin n,
      (Real.sqrt (p i) * Real.sqrt (p j) - (t i * t j) * (X i j * Y i j)) =
      (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (p i) * Real.sqrt (p j)) -
        ∑ i : Fin n, ∑ j : Fin n, (t i * t j) * (X i j * Y i j) := by
    simp only [Finset.sum_sub_distrib]
  have hhalf : (n : ℝ) / 2 * ∑ k : Fin n, |hZ.eigenvalues k| = (n : ℝ) * ∑ i : Fin n, p i := by
    rw [← hsum_p_trace]
    ring
  calc ∑ i : Fin n, ∑ j : Fin n, |Z i j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (p i) * Real.sqrt (p j) - (t i * t j) * (X i j * Y i j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (p i) * Real.sqrt (p j)) -
          ∑ i : Fin n, ∑ j : Fin n, (t i * t j) * (X i j * Y i j) := hsub_sum
    _ ≤ (n : ℝ) * ∑ i : Fin n, p i := by linarith
    _ = (n : ℝ) / 2 * ∑ k : Fin n, |hZ.eigenvalues k| := hhalf.symm

private lemma diagonalDistance_le_half_n_mul_maxOffDiagonal {n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    OMA.S_mo_457111.diagonalDistance A ≤ (n : ℝ) / 2 * OMA.S_mo_457111.maxOffDiagonal A := by
  let S0 : Set ℝ := Set.insert 0 {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}
  have hS0_fin : S0.Finite := by
    refine Set.Finite.insert 0 ?_
    have himg : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|} ⊆
        Set.range (fun p : Fin n × Fin n => |A p.1 p.2|) := by
      rintro r ⟨i, j, _, rfl⟩
      exact ⟨(i, j), rfl⟩
    exact (Set.finite_range _).subset himg
  let M : ℝ := OMA.S_mo_457111.maxOffDiagonal A
  have hM_nonneg : 0 ≤ M := le_csSup hS0_fin.bddAbove (Set.mem_insert 0 _)
  have hM_bound : ∀ i j : Fin n, i ≠ j → |A i j| ≤ M := fun i j hij =>
    le_csSup hS0_fin.bddAbove (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)
  let R : ℝ := (n : ℝ) / 2 * M
  have hR_nonneg : 0 ≤ R := mul_nonneg (by positivity) hM_nonneg
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := Metric.closedBall 0 R
  let Dsub : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    LinearMap.range (Matrix.diagonalLinearMap (Fin n) ℝ ℝ)
  let D : Set (Matrix (Fin n) (Fin n) ℝ) := Dsub
  have hD_eq : D = Set.range (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
    ext X
    simp [D, Dsub, LinearMap.mem_range]
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := K + D
  have hA_mem : A ∈ S := by
    by_contra hA_not
    have hS_conv : Convex ℝ S := (convex_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R).add Dsub.convex
    have hK_compact : IsCompact K := isCompact_closedBall 0 R
    have hD_closed : IsClosed D := Dsub.closed_of_finiteDimensional
    have hS_closed : IsClosed S := by
      refine IsSeqClosed.isClosed fun x l hx hl => ?_
      have hx' : ∀ m, ∃ b d, b ∈ K ∧ d ∈ D ∧ b + d = x m := fun m => by
        rcases hx m with ⟨b, hb, d, hd, hbd⟩
        exact ⟨b, d, hb, hd, hbd⟩
      choose b d hb hd hbd using hx'
      rcases hK_compact.tendsto_subseq hb with ⟨b0, hb0, φ, hφ, hbφ⟩
      have hd_lim : Filter.Tendsto (fun m => d (φ m)) Filter.atTop (nhds (l - b0)) := by
        have heq : (fun m => d (φ m)) = (fun m => x (φ m) - b (φ m)) := by
          ext m i j
          rw [← hbd (φ m)]
          simp
        rw [heq]
        exact (hl.comp hφ.tendsto_atTop).sub hbφ
      have hd0 : l - b0 ∈ D := hD_closed.mem_of_tendsto hd_lim (Filter.Eventually.of_forall fun m => hd (φ m))
      refine ⟨b0, hb0, l - b0, hd0, ?_⟩
      abel
    rcases geometric_hahn_banach_closed_point hS_conv hS_closed hA_not with ⟨f, u, hfS, hfA⟩
    have hf_diag : ∀ d : Fin n → ℝ, f (Matrix.diagonal d) = 0 := by
      intro d
      by_contra hfd
      have hmem : ∀ t : ℝ, t • Matrix.diagonal d ∈ S := fun t => by
        refine ⟨0, Metric.mem_closedBall_self hR_nonneg, t • Matrix.diagonal d, ?_, zero_add _⟩
        rw [hD_eq]
        refine ⟨t • d, ?_⟩
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hbound : ∀ t : ℝ, t * f (Matrix.diagonal d) < u := fun t => by
        have := hfS _ (hmem t)
        simpa [map_smul, smul_eq_mul] using this
      let t0 : ℝ := (|u| + 1) / f (Matrix.diagonal d)
      have ht0 := hbound t0
      have hcalc : t0 * f (Matrix.diagonal d) = |u| + 1 := by
        simp only [t0]
        field_simp [hfd]
      linarith [le_abs_self u]
    let Z : Matrix (Fin n) (Fin n) ℝ := fun i j => (f (Matrix.single i j 1) + f (Matrix.single j i 1)) / 2
    have hZ : Z.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      simp only [Z, add_comm]
    have hZ_diag : ∀ i : Fin n, Z i i = 0 := fun i => by
      have hsingle : Matrix.single i i (1 : ℝ) = Matrix.diagonal (Pi.single i 1) := by
        ext a b
        by_cases ha : i = a <;> by_cases hb : i = b
        · subst ha; subst hb; simp [Matrix.single]
        · subst ha; simp [Matrix.single, hb]
        · subst hb; simp [Matrix.single, Matrix.diagonal_apply, ha]
        · simp [Matrix.single, Matrix.diagonal_apply, ha, hb]
      simp only [Z, hsingle, hf_diag]
      norm_num
    have hf_herm : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsHermitian →
        f X = ∑ i : Fin n, ∑ j : Fin n, X i j * Z i j := by
      intro X hX
      have hX_sum : X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
        · simp [Matrix.single]
        · intro j _ hjb
          simp [Matrix.single, hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          have hia' : ¬ (i = a ∧ j = b) := fun h => hia h.1
          simp [Matrix.single, hia']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      conv_lhs => rw [hX_sum]
      simp only [map_sum, map_smul, smul_eq_mul]
      have hsym : ∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single i j 1) =
          ∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single j i 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hXij : X i j = X j i := by simpa using (hX.apply i j).symm
        rw [hXij]
      have havg : (∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single i j 1)) =
          ∑ i : Fin n, ∑ j : Fin n, X i j * Z i j := by
        have h2 : 2 * ∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single i j 1) =
            (∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single i j 1)) +
              (∑ i : Fin n, ∑ j : Fin n, X i j * f (Matrix.single j i 1)) := by
          linarith
        rw [← Finset.sum_add_distrib] at h2
        have h3 : (∑ i : Fin n, ((∑ j : Fin n, X i j * f (Matrix.single i j 1)) +
              (∑ j : Fin n, X i j * f (Matrix.single j i 1)))) =
            2 * ∑ i : Fin n, ∑ j : Fin n, X i j * Z i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Z]
          ring
        linarith
      exact havg
    let sgn : Fin n → ℝ := fun k => if 0 ≤ hZ.eigenvalues k then 1 else -1
    let B0 : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      R * ∑ k : Fin n, sgn k * (hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis k).ofLp j
    have hB0 : B0.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      dsimp only [B0]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have h_orth : ∀ k l : Fin n,
        ∑ j : Fin n, (hZ.eigenvectorBasis l).ofLp j * (hZ.eigenvectorBasis k).ofLp j =
          if l = k then 1 else 0 := by
      intro k l
      rw [← inner_eq_sum_ofLp]
      by_cases hlk : l = k
      · subst hlk
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hZ.eigenvectorBasis.orthonormal.1 l, one_pow]
      · rw [if_neg hlk, hZ.eigenvectorBasis.orthonormal.2 hlk]
    have hB0_eig : ∀ k : Fin n, B0.toEuclideanLin (hZ.eigenvectorBasis k) =
        (R * sgn k) • hZ.eigenvectorBasis k := by
      intro k
      apply WithLp.ofLp_injective
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      ext i
      simp only [Matrix.mulVec, dotProduct, B0, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin n, (R * ∑ l : Fin n, sgn l * (hZ.eigenvectorBasis l).ofLp i *
              (hZ.eigenvectorBasis l).ofLp j) * (hZ.eigenvectorBasis k).ofLp j
          = ∑ j : Fin n, ∑ l : Fin n, R * (sgn l * (hZ.eigenvectorBasis l).ofLp i *
              ((hZ.eigenvectorBasis l).ofLp j * (hZ.eigenvectorBasis k).ofLp j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin n, ∑ j : Fin n, R * (sgn l * (hZ.eigenvectorBasis l).ofLp i *
              ((hZ.eigenvectorBasis l).ofLp j * (hZ.eigenvectorBasis k).ofLp j)) :=
            Finset.sum_comm
        _ = R * ∑ l : Fin n, sgn l * (hZ.eigenvectorBasis l).ofLp i *
              ∑ j : Fin n, (hZ.eigenvectorBasis l).ofLp j * (hZ.eigenvectorBasis k).ofLp j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = R * ∑ l : Fin n, sgn l * (hZ.eigenvectorBasis l).ofLp i * (if l = k then 1 else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun l _ => by rw [h_orth k l]
        _ = (R * sgn k) * (hZ.eigenvectorBasis k).ofLp i := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
    have hB0_norm : ‖B0‖ ≤ R := by
      refine l2_opNorm_le_of_eigenvectors B0 hZ.eigenvectorBasis (fun k => R * sgn k) hR_nonneg
        hB0_eig ?_
      intro k
      have hsgn : |sgn k| = 1 := by simp only [sgn]; split_ifs <;> norm_num
      rw [abs_mul, hsgn, mul_one, abs_of_nonneg hR_nonneg]
    have hB0_mem : B0 ∈ S := by
      refine ⟨B0, ?_, 0, ?_, add_zero _⟩
      · simpa [K, Metric.mem_closedBall, dist_zero_right] using hB0_norm
      · rw [hD_eq]
        exact ⟨0, by simp⟩
    have hfB0_lt : f B0 < u := hfS B0 hB0_mem
    have hfB0_val : f B0 = R * ∑ k : Fin n, |hZ.eigenvalues k| := by
      rw [hf_herm B0 hB0]
      let G : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
        (sgn k * hZ.eigenvalues l) *
          ((hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) *
          ((hZ.eigenvectorBasis k).ofLp j * (hZ.eigenvectorBasis l).ofLp j)
      have hB0Z_mul : ∀ i j : Fin n, B0 i j * Z i j = R * ∑ k : Fin n, ∑ l : Fin n, G i j k l := by
        intro i j
        rw [hermitian_entry_eq_sum hZ i j]
        dsimp only [B0]
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [G]
        ring
      simp_rw [hB0Z_mul, ← Finset.mul_sum]
      congr 1
      have h_inner_prod :
          (∑ k : Fin n, ∑ l : Fin n, (sgn k * hZ.eigenvalues l) *
            (∑ i : Fin n, (hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) *
            (∑ j : Fin n, (hZ.eigenvectorBasis k).ofLp j * (hZ.eigenvectorBasis l).ofLp j)) =
          ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, G i j k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have h_i : (sgn k * hZ.eigenvalues l) *
            (∑ i : Fin n, (hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) =
            ∑ i : Fin n, (sgn k * hZ.eigenvalues l) *
              ((hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) :=
          Finset.mul_sum _ _ _
        rw [h_i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have h_rearrange :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, G i j k l) =
          ∑ k : Fin n, ∑ l : Fin n, (sgn k * hZ.eigenvalues l) *
            (∑ i : Fin n, (hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) *
            (∑ j : Fin n, (hZ.eigenvectorBasis k).ofLp j * (hZ.eigenvectorBasis l).ofLp j) := by
        rw [h_inner_prod]
        calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, G i j k l
            = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, G i j k l :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, G i j k l := Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, G i j k l :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, G i j k l :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, G i j k l
          = ∑ k : Fin n, ∑ l : Fin n, (sgn k * hZ.eigenvalues l) *
              (∑ i : Fin n, (hZ.eigenvectorBasis k).ofLp i * (hZ.eigenvectorBasis l).ofLp i) *
              (∑ j : Fin n, (hZ.eigenvectorBasis k).ofLp j * (hZ.eigenvectorBasis l).ofLp j) :=
            h_rearrange
        _ = ∑ k : Fin n, ∑ l : Fin n, (sgn k * hZ.eigenvalues l) *
              (if k = l then 1 else 0) * (if k = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [h_orth l k]
        _ = ∑ k : Fin n, |hZ.eigenvalues k| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte, sgn]
              split_ifs with h0
              · rw [one_mul, abs_of_nonneg h0]
              · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
            · intro l _ hlk
              simp [hlk.symm]
            · intro hk
              exact absurd (Finset.mem_univ k) hk
    have hfA_le : f A ≤ M * ∑ i : Fin n, ∑ j : Fin n, |Z i j| := by
      rw [hf_herm A hA, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [hZ_diag i]
      · calc A i j * Z i j ≤ |A i j * Z i j| := le_abs_self _
          _ = |A i j| * |Z i j| := abs_mul _ _
          _ ≤ M * |Z i j| := mul_le_mul_of_nonneg_right (hM_bound i j hij) (abs_nonneg _)
    have htrace := sum_abs_le_half_n_mul_traceNorm hZ hZ_diag
    have hfA_le_B0 : f A ≤ f B0 := by
      calc f A ≤ M * ∑ i : Fin n, ∑ j : Fin n, |Z i j| := hfA_le
        _ ≤ M * ((n : ℝ) / 2 * ∑ k : Fin n, |hZ.eigenvalues k|) :=
          mul_le_mul_of_nonneg_left htrace hM_nonneg
        _ = R * ∑ k : Fin n, |hZ.eigenvalues k| := by simp only [R]; ring
        _ = f B0 := hfB0_val.symm
    linarith
  rcases hA_mem with ⟨B, hB, d, hd, hBd⟩
  rw [hD_eq] at hd
  rcases hd with ⟨dv, rfl⟩
  have hnorm_B : ‖A - Matrix.diagonal dv‖ ≤ R := by
    have heq : A - Matrix.diagonal dv = B := by
      change B + Matrix.diagonal dv = A at hBd
      rw [← hBd, add_sub_cancel_right]
    rw [heq]
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hB
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨dv, rfl⟩) hnorm_B
  rintro _ ⟨d', rfl⟩
  exact norm_nonneg _

end MO457111Proof

theorem OMA.solution : type_of% @OMA.S_mo_457111.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    exact MO457111Proof.diagonalDistance_le_half_n_mul_maxOffDiagonal hn A hA
  · exact MO457111Proof.J0_diagonalDistance hn
  · intro A h hT
    exact MO457111Proof.diagonalDistance_eq_spectralDiameter_div_two hn A h hT
