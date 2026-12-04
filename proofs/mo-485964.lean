import OMAStatements.S_mo_485964

open OMA.S_mo_485964
open Matrix BigOperators

lemma oma485964_det_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (A + diagonal d).det =
      ∑ S : Finset ι, (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det *
        ∏ i ∈ Sᶜ, d i := by
  classical
  calc
    (A + diagonal d).det = (Aᵀ + diagonal d).det := by
      rw [← det_transpose (A + diagonal d), transpose_add, diagonal_transpose]
    _ = ∑ S : Finset ι, Matrix.det (S.piecewise Aᵀ (diagonal d)) := by
      exact (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap.map_add_univ Aᵀ (diagonal d)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      let e : (↥S ⊕ ↥(Sᶜ : Finset ι)) ≃ ι :=
        (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => Finset.mem_compl)).trans
          (Equiv.sumCompl (fun i => i ∈ S))
      let C : Matrix ι ι ℝ := S.piecewise Aᵀ (diagonal d)
      have eL (i : S) : e (Sum.inl i) = i.val := rfl
      have eR (i : (Sᶜ : Finset ι)) : e (Sum.inr i) = i.val := rfl
      let B : Matrix S (Sᶜ : Finset ι) ℝ := fun i j => Aᵀ i.val j.val
      have hC : C.submatrix e e =
          fromBlocks (A.submatrix (fun i : S => i.val) (fun i : S => i.val))ᵀ
            B 0 (diagonal fun i : (Sᶜ : Finset ι) => d i.val) := by
        ext (i | i) (j | j)
        · change C (e (Sum.inl i)) (e (Sum.inl j)) = Aᵀ i.val j.val
          rw [eL, eL]
          change (if i.val ∈ S then Aᵀ i.val else diagonal d i.val) j.val = _
          rw [if_pos i.property]
        · change C (e (Sum.inl i)) (e (Sum.inr j)) = Aᵀ i.val j.val
          rw [eL, eR]
          change (if i.val ∈ S then Aᵀ i.val else diagonal d i.val) j.val = _
          rw [if_pos i.property]
        · change C (e (Sum.inr i)) (e (Sum.inl j)) = 0
          rw [eR, eL]
          have hi : i.val ∉ S := Finset.mem_compl.mp i.property
          have hij : i.val ≠ j.val := fun h => hi (h ▸ j.property)
          change (if i.val ∈ S then Aᵀ i.val else diagonal d i.val) j.val = 0
          rw [if_neg hi, diagonal_apply_ne _ hij]
        · change C (e (Sum.inr i)) (e (Sum.inr j)) = (diagonal fun l : (Sᶜ : Finset ι) => d l.val) i j
          rw [eR, eR]
          have hi : i.val ∉ S := Finset.mem_compl.mp i.property
          change (if i.val ∈ S then Aᵀ i.val else diagonal d i.val) j.val = _
          rw [if_neg hi]
          by_cases h : i = j
          · subst j
            simp
          · have hij : i.val ≠ j.val := fun hh => h (Subtype.ext hh)
            rw [diagonal_apply_ne _ h, diagonal_apply_ne _ hij]
      change C.det = _
      rw [← det_submatrix_equiv_self e C, hC, det_fromBlocks_zero₂₁, det_transpose,
        det_diagonal, Finset.prod_coe_sort]

lemma oma485964_cramer_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) (h : A.det ≠ 0) :
    A.cramer b i = A.det * (A⁻¹ *ᵥ b) i := by
  rw [cramer_eq_adjugate_mulVec, inv_def, Ring.inverse_eq_inv, smul_mulVec]
  change _ = A.det * (A.det⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma oma485964_cramer_gram {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) (i : ι) :
    (Zᵀ * Z).cramer (Zᵀ *ᵥ y) i = (Zᵀ * Z).det * ols Z y i := by
  classical
  let G := Zᵀ * Z
  change G.cramer (Zᵀ *ᵥ y) i = G.det * (G⁻¹ *ᵥ (Zᵀ *ᵥ y)) i
  by_cases h : G.det = 0
  · have hG : G * G.adjugate = 0 := by rw [mul_adjugate, h, zero_smul]
    have hZ : Z * G.adjugate = 0 := by
      ext a j
      let v : ι → ℝ := fun b => G.adjugate b j
      have hv : G *ᵥ v = 0 := by
        funext b
        exact congrFun (congrFun hG b) j
      have hzero : (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 0 := by
        rw [← dotProduct_transpose_mulVec Z v (Z *ᵥ v), mulVec_mulVec]
        change v ⬝ᵥ (G *ᵥ v) = _
        rw [hv, dotProduct_zero]
      have hvec : Z *ᵥ v = 0 := by
        apply dotProduct_self_eq_zero.mp
        exact hzero
      exact congrFun hvec a
    have hGt : Gᵀ = G := by simp [G, transpose_mul]
    have hZA : G.adjugate * Zᵀ = 0 := by
      simpa only [transpose_mul, adjugate_transpose, hGt, transpose_zero] using
        congrArg Matrix.transpose hZ
    rw [h, zero_mul, cramer_eq_adjugate_mulVec, mulVec_mulVec, hZA, zero_mulVec]
    rfl
  · exact oma485964_cramer_inv _ _ _ h

theorem OMA.solution : type_of% @OMA.S_mo_485964.main := by
  classical
  intro n k X y lam hlam
  let A := Xᵀ * X
  let R := A + lam • (1 : Matrix (Fin k) (Fin k) ℝ)
  let b := Xᵀ *ᵥ y
  let G (S : Finset (Fin k)) := (cols X S)ᵀ * cols X S
  let w (S : Finset (Fin k)) := lam ^ (k - S.card) * (G S).det
  have hw (S : Finset (Fin k)) : weight X lam S = w S / R.det := rfl
  have hdiag : lam • (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal (fun _ => lam) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [one_apply_ne h, diagonal_apply_ne _ h]
  have hgram {ι : Type} [Fintype ι] (Z : Matrix (Fin n) ι ℝ) :
      (Zᵀ * Z).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z
  have hR : 0 < R.det := by
    apply PosDef.det_pos
    change (A + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef
    rw [hdiag, add_comm]
    exact (PosDef.diagonal (fun _ => hlam)).add_posSemidef (hgram X)
  have hsub (S : Finset (Fin k)) :
      A.submatrix (fun i : S => i.val) (fun i : S => i.val) = G S := rfl
  have hpow (S : Finset (Fin k)) : (∏ i ∈ Sᶜ, (fun _ : Fin k => lam) i) =
      lam ^ (k - S.card) := by
    simp [Finset.card_compl]
  have hsum : R.det = ∑ S : Finset (Fin k), w S := by
    change (A + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det = _
    rw [hdiag, oma485964_det_diag]
    apply Finset.sum_congr rfl
    intro S _
    rw [hsub, hpow, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro S
    rw [hw]
    exact div_nonneg (mul_nonneg (pow_nonneg hlam.le _) (hgram (cols X S)).det_nonneg) hR.le
  · simp only [hw, ← Finset.sum_div, ← hsum, div_self hR.ne']
  · funext j
    let d (i : Fin k) := if i = j then 0 else lam
    have hupdate : R.updateCol j b = A.updateCol j b + diagonal d := by
      ext p q
      simp only [updateCol_apply, Matrix.add_apply]
      by_cases hq : q = j
      · subst q
        have hzero : diagonal d p j = 0 := by
          by_cases hp : p = j
          · subst p
            simp [d]
          · exact diagonal_apply_ne _ hp
        simp [hzero]
      · have heq : diagonal d p q = diagonal (fun _ => lam) p q := by
          by_cases hp : p = q
          · subst p
            simp [d, hq]
          · rw [diagonal_apply_ne _ hp, diagonal_apply_ne _ hp]
        simp only [hq, if_false, heq]
        change (A + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) p q = _
        rw [hdiag, Matrix.add_apply]
    have hcramer : R.cramer b j =
        ∑ S : Finset (Fin k), w S * subsetOLS X y S j := by
      rw [cramer_apply, hupdate, oma485964_det_diag]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hj : j ∈ S
      · let jS : S := ⟨j, hj⟩
        have hcol :
            (A.updateCol j b).submatrix (fun i : S => i.val) (fun i : S => i.val) =
              (G S).updateCol jS ((cols X S)ᵀ *ᵥ y) := by
          ext p q
          change A.updateCol j b p.val q.val = _
          rw [updateCol_apply, updateCol_apply]
          have he : q = jS ↔ q.val = j := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext (show q.val = jS.val from h)⟩
          by_cases h : q.val = j
          · rw [if_pos h, if_pos (he.mpr h)]
            rfl
          · rw [if_neg h, if_neg (fun hq => h (he.mp hq))]
            rfl
        have hp : (∏ i ∈ Sᶜ, d i) = lam ^ (k - S.card) := by
          rw [← hpow S]
          apply Finset.prod_congr rfl
          intro i hi
          have hine : i ≠ j := fun h => (Finset.mem_compl.mp hi) (h.symm ▸ hj)
          simp [d, hine]
        rw [hcol, hp, ← cramer_apply, oma485964_cramer_gram]
        simp only [subsetOLS, dif_pos hj, w]
        ring
      · have hp : (∏ i ∈ Sᶜ, d i) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_compl.mpr hj)
          simp [d]
        rw [hp]
        simp [subsetOLS, hj]
    change (R⁻¹ *ᵥ b) j = _
    apply (mul_left_cancel₀ hR.ne')
    rw [← oma485964_cramer_inv R b j hR.ne', hcramer]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    field_simp
