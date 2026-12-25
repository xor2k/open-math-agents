import OMAStatements.S_mo_316255

open OMA.S_mo_316255 LinearMap Module

theorem OMA.solution : type_of% @OMA.S_mo_316255.main := by
  intro K _ _ V _ _ _ G _ _ rho F hcomm VG _ hinv
  constructor
  · -- Part 1: Reynolds projection trace formula on V^G
    have hcard_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let P : Module.End K V := (Fintype.card G : K)⁻¹ • ∑ g : G, rho g
    have hP_mem : ∀ v : V, P v ∈ VG := by
      intro v
      simp only [VG, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      intro h
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      have : ∀ g : G, rho h (rho g v) = rho (h * g) v := fun g => by
        rw [map_mul, Module.End.mul_apply]
      simp_rw [this]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
    have hP_fix : ∀ v ∈ VG, P v = v := by
      intro v hv
      simp only [VG, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
      have : ∑ g : G, (rho g) v = ∑ _g : G, v := Finset.sum_congr rfl (fun g _ => hv g)
      rw [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_mul_cancel₀ hcard_ne, one_smul]
    let pMap : V →ₗ[K] VG := P.codRestrict VG hP_mem
    have hcomp : pMap.comp VG.subtype = LinearMap.id := by
      ext v
      exact hP_fix v.1 v.2
    have hFP_eq : VG.subtype.comp ((F.restrict hinv).comp pMap) = F * P := by
      ext v
      simp [Module.End.mul_apply, pMap]
    calc
      LinearMap.trace K VG (F.restrict hinv)
          = LinearMap.trace K VG ((F.restrict hinv).comp (pMap.comp VG.subtype)) := by
              rw [hcomp, LinearMap.comp_id]
      _ = LinearMap.trace K VG (((F.restrict hinv).comp pMap).comp VG.subtype) := by
              rw [LinearMap.comp_assoc]
      _ = LinearMap.trace K V (VG.subtype.comp ((F.restrict hinv).comp pMap)) := by
              exact LinearMap.trace_comp_comm' _ _
      _ = LinearMap.trace K V (F * P) := by rw [hFP_eq]
      _ = LinearMap.trace K V ((Fintype.card G : K)⁻¹ • ∑ g : G, F * rho g) := by
              simp [P, Finset.mul_sum]
      _ = (Fintype.card G : K)⁻¹ * ∑ g : G, LinearMap.trace K V (F * rho g) := by
              rw [map_smul, smul_eq_mul, map_sum]
  · -- Part 2: 2x2 rigid Calabi-Yau Z/2-torsor non-determination obstruction
    refine ⟨Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1], Matrix.diagonal ![1, -1],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply]
    · intro h
      have := congrArg (fun M => M 1 1) h
      norm_num [Matrix.diagonal_apply] at this
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply]
    · norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.diagonal_apply]
    · simp only [Matrix.charpoly_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      ring
    · norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]
