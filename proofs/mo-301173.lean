import OMAStatements.S_mo_301173

open OMA.S_mo_301173
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_301173.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n X Xv _ _ p a av hdiag
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      simp [cartanMat, Matrix.transpose_apply, AddMonoidHom.flip_apply]
    · ext i j
      simp [cartanMat, AddMonoidHom.flip_apply]
    · intro i x
      simp only [OMA.S_mo_301173.refl, map_sub, map_zsmul, AddMonoidHom.sub_apply,
        AddMonoidHom.smul_apply, smul_eq_mul, hdiag i]
      module
    · intro i y
      simp only [dualRefl, map_sub, map_zsmul, smul_eq_mul, hdiag i]
      module
    · intro i x y
      simp only [OMA.S_mo_301173.refl, dualRefl, map_sub, map_zsmul, AddMonoidHom.sub_apply,
        AddMonoidHom.smul_apply, smul_eq_mul, hdiag i]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro h
      have := congr_fun (congr_fun h 1) 2
      simp only [cartanB3, cartanC3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.empty_val', Fin.isValue] at this
      omega
    · intro σ h
      have h01 := congr_fun (congr_fun h 0) 1
      have h12 := congr_fun (congr_fun h 1) 2
      have h21 := congr_fun (congr_fun h 2) 1
      have h02 := congr_fun (congr_fun h 0) 2
      simp only [Matrix.of_apply] at h01 h12 h21 h02
      have ha : σ 0 ≠ σ 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (σ.injective he)
      have hb : σ 0 ≠ σ 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (σ.injective he)
      have hc : σ 1 ≠ σ 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (σ.injective he)
      generalize h0 : σ 0 = i0 at h01 h02 ha hb
      generalize h1 : σ 1 = i1 at h01 h12 h21 ha hc
      generalize h2 : σ 2 = i2 at h02 h12 h21 hb hc
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
        simp_all [cartanB3, cartanC3]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun w hw => hw.1, ?_⟩
      intro hsub
      have h1 : (1 : ℤ) ∈ {w : ℤ | 0 ≤ w} := by norm_num
      have h1' := hsub h1
      rcases h1'.2 with ⟨k, hk⟩
      omega
    · intro w hw
      change (0 ≤ w ∧ Even w) ↔ 2 ∣ w
      constructor
      · rintro ⟨_, k, hk⟩; exact ⟨k, by omega⟩
      · intro hd; exact ⟨hw, by rcases hd with ⟨k, hk⟩; exact ⟨k, by omega⟩⟩
    · norm_num
    · rintro ⟨_, k, hk⟩
      omega
