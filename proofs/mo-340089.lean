import OMAStatements.S_mo_340089
open OMA.S_mo_340089

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  let c : K := b.coord 0 p * b.coord 1 p * b.coord 2 p
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)
  let f : V →ₗ[K] K := c⁻¹ • conic b p
  have he (i : Fin 3) : conic b p ((b.coord i p) • b i) = c := by
    fin_cases i <;>
      simp [c, conic, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.repr_self] <;> ring
  have hn (i : Fin 3) : f ((b.coord i p) • b i) = 1 := by
    change c⁻¹ * conic b p ((b.coord i p) • b i) = 1
    rw [he i, inv_mul_cancel₀ hc]
  have hconic : conic b p = c • f := by
    change conic b p = c • (c⁻¹ • conic b p)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨f, hn, ?_, ?_, hconic, ?_⟩
  · intro g hg
    apply b.ext
    intro i
    apply mul_left_cancel₀ (hp i)
    simpa [map_smul, smul_eq_mul] using (hg i).trans (hn i).symm
  · intro i j
    simp only [LinearMap.mem_ker, map_sub, hn, sub_self]
  · intro a ha
    have hscale : conic b (a • p) = (a * a) • conic b p := by
      apply LinearMap.ext
      intro v
      simp [conic, map_smul, smul_eq_mul] <;> ring
    rw [hscale, hconic]
    ext v
    simp [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, ha, hc]
