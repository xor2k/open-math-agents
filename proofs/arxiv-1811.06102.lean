import OMAStatements.S_arxiv_1811_06102

open OMA.S_arxiv_1811_06102 (averaging)

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06102.main := by
  intro M V _ _ _ j g N hj hN hg
  let D := LinearMap.range (1 - g)
  let C := M ⧸ D
  let S : Module.End ℤ M := ∑ i ∈ Finset.range N, g ^ i
  let A := averaging j g N
  change ∃ e : (C ⧸ Submodule.torsion ℤ C) ≃ₗ[ℤ] LinearMap.range A,
    ∀ x : M, (e (Submodule.Quotient.mk (Submodule.Quotient.mk x)) : V) = A x
  have hA (x : M) : A x = (N : ℚ)⁻¹ • j (S x) := rfl
  -- The geometric sum vanishes on the image of 1 - g.
  have htel : S * (1 - g) = 0 := by
    dsimp only [S]
    rw [geom_sum_mul_neg, hg, sub_self]
  have hdesc : D ≤ LinearMap.ker A := by
    rintro _ ⟨x, rfl⟩
    have hx : S ((1 - g) x) = 0 := LinearMap.congr_fun htel x
    rw [LinearMap.mem_ker, hA, hx, map_zero, smul_zero]
  let f : C →ₗ[ℤ] V := D.liftQ A hdesc
  have hf (x : M) : f (D.mkQ x) = A x := rfl
  -- Every power of g acts as the identity on the coinvariants.
  have hqg (x : M) : D.mkQ (g x) = D.mkQ x := by
    have hx : D.mkQ ((1 - g) x) = 0 :=
      (Submodule.Quotient.mk_eq_zero D).mpr ⟨x, rfl⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero] at hx
    exact hx.symm
  have hqpow (i : ℕ) (x : M) : D.mkQ ((g ^ i) x) = D.mkQ x := by
    induction i with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ i ih => rw [pow_succ', Module.End.mul_apply, hqg, ih]
  have hqS (x : M) : D.mkQ (S x) = N • D.mkQ x := by
    simp [S, LinearMap.sum_apply, map_sum, hqpow]
  have hker : LinearMap.ker f = Submodule.torsion ℤ C := by
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_torsion_iff]
    constructor
    · obtain ⟨x, rfl⟩ := D.mkQ_surjective y
      intro hy
      have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [hf, hA] at hy
      have hjS : j (S x) = 0 := (smul_eq_zero_iff_right (inv_ne_zero hNq)).mp hy
      have hS : S x = 0 := hj (hjS.trans j.map_zero.symm)
      have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
      refine ⟨⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr hNz⟩, ?_⟩
      change (N : ℤ) • D.mkQ x = 0
      rw [natCast_zsmul, ← hqS, hS, map_zero]
    · rintro ⟨a, ha⟩
      have haz : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      change (a : ℤ) • y = 0 at ha
      have h : (a : ℤ) • f y = 0 := by rw [← map_smul, ha, map_zero]
      rw [← Int.cast_smul_eq_zsmul ℚ] at h
      exact (smul_eq_zero_iff_right (Int.cast_ne_zero.mpr haz)).mp h
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (Submodule.range_liftQ D A hdesc)))
  refine ⟨e, fun x => ?_⟩
  simpa [e, LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk] using hf x
