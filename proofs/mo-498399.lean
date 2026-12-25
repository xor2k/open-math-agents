import OMAStatements.S_mo_498399

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_498399.main := by
  intro K V _ _ _ _ F
  have hroot_iff : ∀ {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (T : Module.End K W),
      T.charpoly.eval 1 = 0 ↔ LinearMap.ker (T - LinearMap.id) ≠ ⊥ := by
    intro W _ _ _ T
    let b := Module.finBasis K W
    rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
    simp only [map_one, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv_ne, hv0⟩
      rw [Submodule.ne_bot_iff]
      refine ⟨b.equivFun.symm v, ?_, ?_⟩
      · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        apply b.equivFun.injective
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
        have hTv : b.equivFun (T (b.equivFun.symm v)) =
            (LinearMap.toMatrix b b T).mulVec v := by
          have h := (LinearMap.toMatrix_mulVec_repr b b T (b.equivFun.symm v)).symm
          change b.equivFun (T (b.equivFun.symm v)) =
            (LinearMap.toMatrix b b T).mulVec (b.equivFun (b.equivFun.symm v)) at h
          rwa [b.equivFun.apply_symm_apply] at h
        rw [hTv, b.equivFun.apply_symm_apply, ← hv0]
      · intro h0
        apply hv_ne
        have := congrArg b.equivFun h0
        rw [b.equivFun.apply_symm_apply, map_zero] at this
        exact this
    · intro hne
      rw [Submodule.ne_bot_iff] at hne
      obtain ⟨w, hw, hw_ne⟩ := hne
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw
      refine ⟨b.equivFun w, ?_, ?_⟩
      · intro h0
        apply hw_ne
        apply b.equivFun.injective
        simpa using h0
      · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        have hTw : (LinearMap.toMatrix b b T).mulVec (b.equivFun w) = b.equivFun (T w) :=
          LinearMap.toMatrix_mulVec_repr b b T w
        rw [hTw, hw]
  have hchar_eval : F.charpoly.eval 1 = 0 ↔ LinearMap.ker (F - LinearMap.id) ≠ ⊥ := hroot_iff F
  let U := LinearMap.ker (F - LinearMap.id)
  have hUinv : ∀ u ∈ U, F u ∈ U := by
    intro u hu
    simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
    rw [hu]
    exact hu
  have hge : Module.finrank K U ≤ F.charpoly.rootMultiplicity 1 := by
    obtain ⟨W₀, hcompl₀⟩ := Submodule.exists_isCompl U
    let e₀ : (U × W₀) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U W₀ hcompl₀
    let bU := Module.finBasis K U
    let bW := Module.finBasis K W₀
    let M : Matrix (Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W₀))
        (Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W₀)) K :=
      LinearMap.toMatrix (bU.prod bW) (bU.prod bW) (e₀.symm.conj F)
    have hblock : M = Matrix.fromBlocks (1 : Matrix _ _ K) (M.toBlocks₁₂) 0 (M.toBlocks₂₂) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          simp [M, LinearMap.toMatrix_apply, Matrix.one_apply]
          have hFj : F (bU j : V) = (bU j : V) := by
            have hj := (bU j).2
            simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
              sub_eq_zero] at hj
            exact hj
          have he0 : e₀ (bU j, 0) = (bU j : V) := by simp [e₀]
          have he : e₀.symm (bU j : V) = (bU j, 0) := by
            apply e₀.injective
            simp [e₀]
          rw [he0, hFj, he]
          simp [bU.repr_self, Finsupp.single_apply, eq_comm]
        | inr j => rfl
      | inr i =>
        cases j with
        | inl j =>
          simp [M, LinearMap.toMatrix_apply]
          have hFj : F (bU j : V) = (bU j : V) := by
            have hj := (bU j).2
            simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
              sub_eq_zero] at hj
            exact hj
          have he0 : e₀ (bU j, 0) = (bU j : V) := by simp [e₀]
          have he : e₀.symm (bU j : V) = (bU j, 0) := by
            apply e₀.injective
            simp [e₀]
          rw [he0, hFj, he]
          simp
        | inr j => rfl
    have hcp : F.charpoly = (X - C (1 : K)) ^ Module.finrank K U * M.toBlocks₂₂.charpoly := by
      rw [← LinearEquiv.charpoly_conj e₀.symm F, ← LinearMap.charpoly_toMatrix _ (bU.prod bW)]
      change M.charpoly = _
      have hblk := Matrix.charpoly_fromBlocks_zero₂₁ (1 : Matrix (Fin (Module.finrank K U)) _ K)
        M.toBlocks₁₂ M.toBlocks₂₂
      rw [hblock, hblk, Matrix.charpoly_one, Fintype.card_fin]
      simp [map_one]
    rw [hcp]
    have hpow_ne : (X - C (1 : K)) ^ Module.finrank K U ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
    have hD_ne : M.toBlocks₂₂.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hD_ne),
      Polynomial.rootMultiplicity_X_sub_C_pow]
    omega
  refine ⟨hge, ?_, hchar_eval⟩
  intro W hcompl hWinv
  let FU : Module.End K U := F.restrict hUinv
  let FW : Module.End K W := F.restrict hWinv
  have hFU_id : FU = LinearMap.id := by
    ext ⟨u, hu⟩
    simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu
    change F u = u
    exact hu
  have hsplit : F.charpoly = FU.charpoly * FW.charpoly := by
    let e : (U × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U W hcompl
    have hconj : F.charpoly = (e.symm.conj F).charpoly := by
      exact (LinearEquiv.charpoly_conj e.symm F).symm
    rw [hconj]
    have hprod : e.symm.conj F = LinearMap.prodMap FU FW := by
      apply LinearMap.ext
      rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      apply e.injective
      change e (e.symm (F (e (⟨u, hu⟩, ⟨w, hw⟩)))) = e (FU ⟨u, hu⟩, FW ⟨w, hw⟩)
      rw [e.apply_symm_apply]
      change F (u + w) = F u + F w
      exact map_add F u w
    rw [hprod]
    exact LinearMap.charpoly_prodMap FU FW
  have hchar_id : (LinearMap.id : Module.End K U).charpoly = (X - C (1 : K)) ^ Module.finrank K U := by
    let b := Module.finBasis K U
    rw [← LinearMap.charpoly_toMatrix (LinearMap.id : Module.End K U) b, LinearMap.toMatrix_id,
      Matrix.charpoly_one, Fintype.card_fin]
    simp [map_one]
  rw [hsplit, hFU_id, hchar_id]
  have hFW_ne : FW.charpoly.eval 1 ≠ 0 := by
    intro h0
    have hkerW : LinearMap.ker (FW - LinearMap.id) ≠ ⊥ := (hroot_iff FW).mp h0
    rw [Submodule.ne_bot_iff] at hkerW
    obtain ⟨⟨w, hw⟩, hmem, hne⟩ := hkerW
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
    have hwU : w ∈ U := by
      simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact congrArg Subtype.val hmem
    have hw0 : w = 0 := by
      have hbot : w ∈ U ⊓ W := ⟨hwU, hw⟩
      rw [hcompl.inf_eq_bot] at hbot
      exact hbot
    apply hne
    ext
    exact hw0
  have hpow_ne : (X - C (1 : K)) ^ Module.finrank K U ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
  have hFW_poly_ne : FW.charpoly ≠ 0 := (LinearMap.charpoly_monic FW).ne_zero
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hFW_poly_ne)]
  have hFW_mult : FW.charpoly.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero hFW_ne
  rw [hFW_mult, add_zero]
  exact Polynomial.rootMultiplicity_X_sub_C_pow 1 (Module.finrank K U)
