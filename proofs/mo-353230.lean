import OMAStatements.S_mo_353230
open OMA.S_mo_353230
open Matrix
open scoped BigOperators ComplexOrder

namespace MOSpectral

lemma mem_roots_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ M.charpoly.roots ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨he, hn⟩ := Module.End.hasEigenvector_iff.mp hv
    exact ⟨v, hn, Module.End.mem_eigenspace_iff.mp he⟩
  · rintro ⟨v, hn, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩)

lemma conjTranspose_complexify {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (complexify A)ᴴ = complexify Aᵀ := by
  ext i j : 1
  simp [complexify, Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma complexify_neg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    complexify (-S) = -complexify S := by
  ext i j : 1
  simp [complexify]

lemma complexify_add {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) :
    complexify (A + S) = complexify A + complexify S := by
  ext i j : 1
  simp [complexify]

lemma shift_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (a : ℝ)
    (ha : ∀ z ∈ M.charpoly.roots, z.re ≤ a) :
    ((a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef := by
  let B := (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M
  have hB : B.IsHermitian := by
    exact (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint] :
      IsSelfAdjoint (a : ℂ))).sub hM
  apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change 0 ≤ hB.eigenvalues i
  let v := (hB.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg (WithLp.toLp 2) he
    exact hB.eigenvectorBasis.toBasis.ne_zero i (by simpa [v] using hh)
  have he : B *ᵥ v = (hB.eigenvalues i : ℂ) • v :=
    hB.mulVec_eigenvectorBasis i
  have hz : ((a : ℂ) - (hB.eigenvalues i : ℂ)) ∈ M.charpoly.roots := by
    apply (mem_roots_iff M _).mpr
    refine ⟨v, hv, ?_⟩
    dsimp [B] at he
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    change (a : ℂ) • v - M *ᵥ v = (hB.eigenvalues i : ℂ) • v at he
    rw [sub_smul, ← he]
    abel
  have h := ha _ hz
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith

lemma skew_real_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Kᴴ = -K) (v : Fin n → ℂ) :
    (star v ⬝ᵥ K *ᵥ v).re = 0 := by
  have h : star (star v ⬝ᵥ K *ᵥ v) = -(star v ⬝ᵥ K *ᵥ v) := by
    rw [← star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      hK, Matrix.neg_mulVec, dotProduct_neg]
  have hr := congrArg Complex.re h
  change (starRingEnd ℂ (star v ⬝ᵥ K *ᵥ v)).re =
    (-(star v ⬝ᵥ K *ᵥ v)).re at hr
  rw [Complex.conj_re, Complex.neg_re] at hr
  linarith

lemma self_dot {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  exact Complex.mul_conj (v i)

lemma root_re_le {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hM : M.IsHermitian) (hK : Kᴴ = -K)
    (ha : ∀ z ∈ M.charpoly.roots, z.re ≤ a)
    (z : ℂ) (hz : z ∈ (M + K).charpoly.roots) : z.re ≤ a := by
  obtain ⟨v, hv, he⟩ := (mem_roots_iff (M + K) z).mp hz
  let B := (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M
  have hB : B.PosSemidef := shift_posSemidef M hM a ha
  have hvec : B *ᵥ v = ((a : ℂ) - z) • v + K *ᵥ v := by
    rw [Matrix.add_mulVec] at he
    dsimp [B]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (a : ℂ) • v - M *ᵥ v = ((a : ℂ) - z) • v + K *ᵥ v
    rw [sub_smul, ← he]
    abel
  have hq := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg v)).1
  rw [hvec, dotProduct_add, dotProduct_smul, Complex.add_re, skew_real_zero K hK,
    add_zero, self_dot, smul_eq_mul, Complex.mul_re] at hq
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re] at hq
  have hp : 0 < ∑ i, Complex.normSq (v i) := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hp)

lemma trace_average {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z ∈ M.charpoly.roots, (∀ w ∈ M.charpoly.roots, w.re ≤ z.re) ∧
      M.trace.re / n ≤ z.re := by
  classical
  let r := M.charpoly.roots
  have hc : r.card = n := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : r.toFinset.Nonempty := by
    by_contra! h
    have hzero : r = 0 := by simpa using h
    simp [hzero] at hc
    omega
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image r.toFinset Complex.re hne
  have hbound : ∀ w ∈ r, w.re ≤ z.re := by
    intro w hw
    exact hmax w (Multiset.mem_toFinset.mpr hw)
  refine ⟨z, Multiset.mem_toFinset.mp hz, hbound, ?_⟩
  have hsum : (r.map Complex.re).sum ≤ (r.map Complex.re).card • z.re := by
    apply Multiset.sum_le_card_nsmul
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact hbound w hw
  have htrace : (r.map Complex.re).sum = M.trace.re := by
    change (r.map Complex.reAddGroupHom).sum = Complex.reAddGroupHom M.trace
    rw [← map_multiset_sum, Matrix.trace_eq_sum_roots_charpoly]
  rw [htrace, Multiset.card_map, hc, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
    (by simpa only [mul_comm] using hsum)

lemma trace_complexify_add_skew {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = -S) : (complexify (A + S)).trace.re = A.trace := by
  have hd (i : Fin n) : S i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hS
    change S i i = -(S i i) at h
    linarith
  have h : (complexify (A + S)).trace = (A.trace : ℂ) := by
    simp [Matrix.trace, complexify, hd, Complex.ofReal_sum]
  exact_mod_cast congrArg Complex.re h

end MOSpectral

theorem OMA.solution : type_of% @OMA.S_mo_353230.main := by
  intro n hn A S hA hS a _ ha
  obtain ⟨z, hz, hmax, havg⟩ := MOSpectral.trace_average hn (complexify (A + S))
  have hs : (complexify S)ᴴ = -complexify S := by
    rw [MOSpectral.conjTranspose_complexify, hS, MOSpectral.complexify_neg]
  have hm : (complexify A).IsHermitian := by
    change (complexify A)ᴴ = complexify A
    rw [MOSpectral.conjTranspose_complexify, hA]
  have hle : z.re ≤ a := MOSpectral.root_re_le (complexify A) (complexify S) a
    hm hs ha z (by simpa only [← MOSpectral.complexify_add] using hz)
  rw [MOSpectral.trace_complexify_add_skew A S hS] at havg
  refine ⟨z, hz, hmax, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_le_sub_left havg _
