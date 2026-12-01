import OMAStatements.S_mo_230612

namespace OMA.Mo230612

open scoped BigOperators Matrix
open OMA.S_mo_230612

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

-- Reducing exponents modulo m leaves a scalar times a bounded monomial.
private theorem monomialBasis {m : ℕ} (hm : 0 < m) (z a : K)
    (hz : z ^ m = 1) (ha : a ^ m = (p : K))
    (hgen : IntermediateField.adjoin ℚ_[p] ({z, a} : Set K) = ⊤) :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℚ_[p] K),
      ∀ i, ∃ e f : Fin m, B i = z ^ e.val * a ^ f.val := by
  classical
  let S : Set K := Set.range fun ij : Fin m × Fin m ↦ z ^ ij.1.val * a ^ ij.2.val
  have hadj : Algebra.adjoin ℚ_[p] ({z, a} : Set K) = ⊤ := by
    exact (IntermediateField.adjoin_toSubalgebra _).symm.trans
      (congrArg IntermediateField.toSubalgebra hgen)
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] S := by
    rw [← Algebra.top_toSubmodule, ← hadj, Algebra.adjoin_eq_span]
    apply Submodule.span_le.2
    intro x hx
    obtain ⟨i, j, hij⟩ := (Submonoid.mem_closure_pair z a x).mp hx
    have reduce (y : K) (k : ℕ) :
        y ^ k = (y ^ m) ^ (k / m) * y ^ (k % m) := by
      conv_lhs => rw [← Nat.div_add_mod k m]
      rw [pow_add, pow_mul]
    rw [← hij, reduce z i, reduce a j, hz, one_pow, one_mul, ha]
    have hmem : z ^ (i % m) * a ^ (j % m) ∈ Submodule.span ℚ_[p] S :=
      Submodule.subset_span ⟨(⟨i % m, Nat.mod_lt _ hm⟩, ⟨j % m, Nat.mod_lt _ hm⟩), rfl⟩
    change _ ∈ Submodule.span ℚ_[p] S
    rw [mul_left_comm]
    simpa only [Algebra.smul_def, map_pow, map_natCast] using
      (Submodule.span ℚ_[p] S).smul_mem ((p : ℚ_[p]) ^ (j / m)) hmem
  let B₀ := Module.Basis.ofSpan hspan
  let I := ((LinearIndepOn.extend (linearIndepOn_empty ℚ_[p] (id : K → K))
      (Set.empty_subset S)) : Set K)
  have hI : I.Finite :=
    (Set.finite_range _).subset ((linearIndepOn_empty ℚ_[p] (id : K → K)).extend_subset _)
  let e := @Fintype.equivFin I hI.fintype
  refine ⟨_, B₀.reindex e, fun i ↦ ?_⟩
  have hi := Module.Basis.ofSpan_subset hspan (Set.mem_range_self (e.symm i))
  obtain ⟨⟨j, k⟩, hjk⟩ := hi
  exact ⟨j, k, (Module.Basis.reindex_apply _ _ _).trans hjk.symm⟩

private theorem spectral_sum_le {L ι : Type*} [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L] {s : Finset ι} {f : ι → L} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, spectralNorm ℚ_[p] L (f i) ≤ r) :
    spectralNorm ℚ_[p] L (∑ i ∈ s, f i) ≤ r := by
  classical
  by_cases hs : s.Nonempty
  · exact (isNonarchimedean_spectralNorm.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ hf)
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hs, spectralNorm_zero] using hr

omit [FiniteDimensional ℚ_[p] K] in
private theorem spectral_embedding (σ : K →ₐ[ℚ_[p]] AlgebraicClosure K) (x : K) :
    spectralNorm ℚ_[p] (AlgebraicClosure K) (σ x) = spectralNorm ℚ_[p] K x := by
  simp only [spectralNorm, minpoly.algHom_eq σ σ.injective]

private theorem normValue_eq (x : K) :
    normValue (p := p) x = spectralNorm ℚ_[p] K x ^ Module.finrank ℚ_[p] K := by
  classical
  let L := AlgebraicClosure K
  calc
    _ = spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L (Algebra.norm ℚ_[p] x)) :=
      (spectralNorm_extends _).symm
    _ = spectralNorm ℚ_[p] L (∏ σ : K →ₐ[ℚ_[p]] L, σ x) := by
      rw [Algebra.norm_eq_prod_embeddings]
    _ = _ := by
      change spectralMulAlgNorm ℚ_[p] L (∏ σ : K →ₐ[ℚ_[p]] L, σ x) = _
      rw [map_prod]
      unfold L
      simp only [spectralMulAlgNorm_def, spectral_embedding, Finset.prod_const,
        Finset.card_univ, Fintype.card_eq_nat_card]
      exact congrArg (spectralNorm ℚ_[p] K x ^ ·)
        (Field.finSepDegree_eq_finrank_of_isSeparable ℚ_[p] K)

private theorem trace_bound {x : K} (hx : spectralNorm ℚ_[p] K x ≤ 1) :
    ‖Algebra.trace ℚ_[p] K x‖ ≤ 1 := by
  classical
  let L := AlgebraicClosure K
  rw [← spectralNorm_extends (L := L), trace_eq_sum_embeddings L]
  exact spectral_sum_le zero_le_one fun σ _ ↦ (spectral_embedding σ x).trans_le hx

private theorem det_bound {d : ℕ} (T : Matrix (Fin d) (Fin d) ℚ_[p])
    (hT : ∀ i j, ‖T i j‖ ≤ 1) : ‖T.det‖ ≤ 1 := by
  let U : Matrix (Fin d) (Fin d) ℤ_[p] := fun i j ↦ ⟨T i j, hT i j⟩
  have heq : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix U = T := by
    ext i j
    rfl
  rw [← heq, ← RingHom.map_det]
  exact PadicInt.norm_le_one U.det

-- Cramer's rule bounds every coordinate after scaling by the trace discriminant.
private theorem discr_coordinates {d : ℕ} (B : Module.Basis (Fin d) ℚ_[p] K)
    (hB : ∀ i, spectralNorm ℚ_[p] K (B i) ≤ 1) :
    ∃ D : ℕ, ‖basisDiscr B‖ = ((p : ℝ) ^ D)⁻¹ ∧
      ∀ x : K, spectralNorm ℚ_[p] K x ≤ 1 →
        ∀ i, ‖(p : ℚ_[p]) ^ D * B.equivFun x i‖ ≤ 1 := by
  classical
  let T := Algebra.traceMatrix ℚ_[p] B
  have hT : ∀ i j, ‖T i j‖ ≤ 1 := by
    intro i j
    apply trace_bound
    change spectralNorm ℚ_[p] K (B i * B j) ≤ 1
    rw [← spectralMulAlgNorm_def, map_mul, spectralMulAlgNorm_def, spectralMulAlgNorm_def]
    exact mul_le_one₀ (hB i) (spectralNorm_nonneg _) (hB j)
  have hdet : T.det ≠ 0 := Algebra.discr_not_zero_of_basis _ B
  have hv := (Padic.norm_le_one_iff_val_nonneg T.det).mp (det_bound T hT)
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le hv
  have hnorm : ‖T.det‖ = ((p : ℝ) ^ D)⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation hdet, hD, zpow_neg, zpow_natCast]
  refine ⟨D, hnorm, fun x hx i ↦ ?_⟩
  let b : Fin d → ℚ_[p] := fun j ↦ Algebra.trace ℚ_[p] K (x * B j)
  have hb : ∀ j, ‖b j‖ ≤ 1 := by
    intro j
    apply trace_bound
    rw [← spectralMulAlgNorm_def, map_mul, spectralMulAlgNorm_def, spectralMulAlgNorm_def]
    exact mul_le_one₀ hx (spectralNorm_nonneg _) (hB j)
  have hmul : T *ᵥ B.equivFun x = b := Algebra.traceMatrix_of_basis_mulVec B x
  have hcramer : Matrix.cramer T b i = T.det * B.equivFun x i := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hmul, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hC : ‖Matrix.cramer T b i‖ ≤ 1 := by
    rw [Matrix.cramer_apply]
    apply det_bound
    intro j k
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hb j
    · exact hT j k
  rw [hcramer, norm_mul, hnorm] at hC
  simpa only [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast] using hC

private theorem padic_approx {y : ℚ_[p]} (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ∃ c : Fin (p ^ k), ‖y - (c.val : ℚ_[p])‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
  let t : ℤ_[p] := ⟨y, hy⟩
  refine ⟨⟨t.appr k, t.appr_lt k⟩, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (t - (t.appr k : ℤ_[p])) k).mpr (t.appr_spec k)
  simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast,
    zpow_neg, zpow_natCast] using h

private theorem sample_approx {d : ℕ} (B : Module.Basis (Fin d) ℚ_[p] K)
    (hB : ∀ i, spectralNorm ℚ_[p] K (B i) ≤ 1) (D : ℕ) (x : K)
    (hx : ∀ i, ‖(p : ℚ_[p]) ^ D * B.equivFun x i‖ ≤ 1) :
    ∃ c : Fin d → Fin (p ^ (D + 2)),
      spectralNorm ℚ_[p] K (x - sample B D c) ≤ ((p : ℝ) ^ 2)⁻¹ := by
  classical
  choose c hc using fun i ↦ padic_approx (hx i) (D + 2)
  refine ⟨c, ?_⟩
  let q : ℚ_[p] := (p : ℚ_[p]) ^ D
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have heq : x - sample B D c =
      ∑ i, (q⁻¹ * (q * B.equivFun x i - (c i).val)) • B i := by
    have hsum : ∑ i, B.equivFun x i • B i = x := B.sum_equivFun x
    change x - (algebraMap ℚ_[p] K q)⁻¹ * (∑ i, (c i).val • B i) = _
    simp only [← map_inv₀, ← Algebra.smul_def]
    conv_lhs => rw [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, ← sub_smul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  rw [heq]
  apply spectral_sum_le (by positivity)
  intro i _
  rw [← spectralMulAlgNorm_def, map_smul_eq_mul, norm_mul, norm_inv,
    spectralMulAlgNorm_def]
  calc
    ‖q‖⁻¹ * ‖q * B.equivFun x i - ↑(c i).val‖ * spectralNorm ℚ_[p] K (B i)
        ≤ ‖q‖⁻¹ * (((p : ℝ) ^ (D + 2))⁻¹) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i) (by positivity)) (hB i)
        (spectralNorm_nonneg _) (by positivity)
    _ = _ := by
      simp only [q, Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_inv, mul_one, pow_add]
      field_simp

end OMA.Mo230612

open OMA.S_mo_230612 OMA.Mo230612 in
theorem OMA.solution : type_of% @OMA.S_mo_230612.main := by
  classical
  intro p n hp _ K _ _ _ z a hz ha hgen
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp₁
  have hpinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp₀).2 hp₁
  have hm : 0 < p ^ n := pow_pos hp.out.pos _
  obtain ⟨d, B, hmon⟩ := monomialBasis hm z a hz.pow_eq_one ha hgen
  let N := spectralMulAlgNorm ℚ_[p] K
  have hpN : N (p : K) = (p : ℝ)⁻¹ := by
    change spectralNorm ℚ_[p] K (p : K) = _
    rw [← map_natCast (algebraMap ℚ_[p] K), spectralNorm_extends, Padic.norm_p]
  have hzN : N z ≤ 1 := by
    by_contra! h
    have hpow := one_lt_pow₀ h hm.ne'
    rw [← map_pow, hz.pow_eq_one, map_one] at hpow
    exact (lt_irrefl _ hpow)
  have haN : N a ≤ 1 := by
    by_contra! h
    have hpow := one_lt_pow₀ h hm.ne'
    rw [← map_pow, ha, hpN] at hpow
    exact (lt_asymm hpow hpinv)
  have hB (i : Fin d) : N (B i) ≤ 1 := by
    obtain ⟨e, f, heq⟩ := hmon i
    rw [heq, map_mul, map_pow, map_pow]
    exact mul_le_one₀ (pow_le_one₀ (apply_nonneg N z) hzN)
      (pow_nonneg (apply_nonneg N a) _) (pow_le_one₀ (apply_nonneg N a) haN)
  obtain ⟨D, hD, hcoord⟩ := discr_coordinates B hB
  refine ⟨d, B, hmon, D, hD, ?_⟩
  have hdeg : Module.finrank ℚ_[p] K ≠ 0 := (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne'
  have hnorm (x : K) : normValue (p := p) x = N x ^ Module.finrank ℚ_[p] K := normValue_eq x
  have hlt (x : K) : normValue (p := p) x < 1 ↔ N x < 1 := by
    rw [hnorm]
    simpa only [one_pow] using pow_lt_pow_iff_left₀ (apply_nonneg N x) zero_le_one hdeg
  have hsmall : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := by
    rw [← inv_pow, pow_two]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hpinv (inv_pos.mpr hp₀)
  -- The norm is preserved when the rounding error has strictly smaller norm.
  have happrox (x : K) (hlo : (p : ℝ)⁻¹ ≤ N x) (hhi : N x ≤ 1) :
      ∃ c : Fin d → Fin (p ^ (D + 2)), normValue (p := p) (sample B D c) = normValue (p := p) x := by
    obtain ⟨c, hc⟩ := sample_approx B hB D x (hcoord x hhi)
    have herror : N (x - sample B D c) < N x := (lt_of_le_of_lt hc hsmall).trans_le hlo
    have hna : IsNonarchimedean N := isNonarchimedean_spectralNorm
    have h := hna.add_eq_left_of_lt
      (x := x) (y := -(x - sample B D c)) (by simpa only [map_neg_eq_map] using herror)
    rw [← sub_eq_add_neg, sub_sub_cancel] at h
    exact ⟨c, by rw [hnorm, hnorm, h]⟩
  let V (c : Fin d → Fin (p ^ (D + 2))) := normValue (p := p) (sample B D c)
  let S := Finset.univ.filter fun c ↦ 0 < V c ∧ V c < 1
  obtain ⟨c₀, hc₀⟩ := happrox (p : K) hpN.ge (hpN.trans_le hpinv.le)
  have hc₀S : c₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, V, hc₀]
    exact ⟨by rw [hnorm, hpN]; positivity, (hlt _).2 (hpN.trans_lt hpinv)⟩
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image V ⟨c₀, hc₀S⟩
  have hcV : 0 < V c ∧ V c < 1 := (Finset.mem_filter.mp hc).2
  refine ⟨c, hcV.1, hcV.2, fun x hx₀ hx₁ ↦ ?_⟩
  by_cases hx : (p : ℝ)⁻¹ ≤ N x
  · obtain ⟨b, hb⟩ := happrox x hx ((hlt x).1 hx₁).le
    have hbS : b ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, V, hb]
      exact ⟨hx₀, hx₁⟩
    exact hb ▸ hmax b hbS
  · have hxp : normValue (p := p) x ≤ normValue (p := p) (p : K) := by
      rw [hnorm, hnorm]
      exact pow_le_pow_left₀ (apply_nonneg N x) ((not_le.mp hx).le.trans hpN.ge) _
    exact hxp.trans (hc₀ ▸ hmax c₀ hc₀S)
