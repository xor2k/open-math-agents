import OMAStatements.S_arxiv_1801_01942

open OMA.S_arxiv_1801_01942

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hperiod hcoprime
  let N := cyclicNorm p X
  let D := X ^ l - 1
  change N.range = D.ker ∧ D.range = N.ker

  -- The geometric sums telescope on either side of the difference map.
  have hDN : D * N = 0 := by
    rw [show D = cyclicNorm l X * (X - 1) from (geom_sum_mul X l).symm, mul_assoc]
    simp [N, cyclicNorm, mul_geom_sum, hperiod]
  have hND : N * D = 0 := by
    rw [show D = (X - 1) * cyclicNorm l X from (mul_geom_sum X l).symm, ← mul_assoc]
    simp [N, cyclicNorm, geom_sum_mul, hperiod]

  obtain ⟨k, _, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcoprime hp
  have hgenerator : (X ^ l) ^ k = X := by
    rw [← pow_mul, pow_eq_pow_mod (l * k) hperiod, hk, pow_one]
  have pow_fixed (T : Module.End ℂ V) (v : V) (hv : T v = v) (r : ℕ) :
      (T ^ r) v = v := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, Module.End.mul_apply, hv, ih]

  have hfirst : N.range = D.ker := by
    apply le_antisymm (LinearMap.range_le_ker_iff.mpr hDN)
    intro v hv
    have hv_l : (X ^ l) v = v := by
      simpa [D, LinearMap.sub_apply, sub_eq_zero] using LinearMap.mem_ker.mp hv
    have hv_X : X v = v := by
      rw [← hgenerator]
      exact pow_fixed (X ^ l) v hv_l k
    have hNv : N v = (p : ℂ) • v := by
      simp only [N, cyclicNorm, LinearMap.sum_apply, pow_fixed X v hv_X,
        Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨(p : ℂ)⁻¹ • v, by rw [map_smul, hNv, inv_smul_smul₀ hp_ne]⟩

  refine ⟨hfirst, Submodule.eq_of_le_of_finrank_le (LinearMap.range_le_ker_iff.mpr hND) ?_⟩
  have hN_dim := N.finrank_range_add_finrank_ker
  have hD_dim := D.finrank_range_add_finrank_ker
  rw [hfirst] at hN_dim
  omega
