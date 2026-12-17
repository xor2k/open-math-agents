import OMAStatements.S_mo_486469

namespace OMA.S_mo_486469.Proof

private theorem jpss_twist_shift (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
    (π : J.Rep n) (σ : J.Rep m) (χ : J.Char) (ψ : J.AddChar) :
    J.gamma s (J.twist π χ) σ ψ = J.gamma s π (J.twist σ χ) ψ := by
  rcases J.exists_nonzero_zeta s (J.twist π χ) σ with ⟨W₁, W', h_nz⟩
  rcases J.twistWhit_surj χ W₁ with ⟨W, rfl⟩
  have h_eq :
      J.mul (J.gamma s (J.twist π χ) σ ψ) (J.zeta s (J.twistWhit χ W) W') =
      J.mul (J.gamma s π (J.twist σ χ) ψ) (J.zeta s (J.twistWhit χ W) W') := by
    calc
      J.mul (J.gamma s (J.twist π χ) σ ψ) (J.zeta s (J.twistWhit χ W) W')
          = J.dualZeta s (J.twistWhit χ W) W' :=
            (J.func_eq s (J.twist π χ) σ ψ (J.twistWhit χ W) W').symm
      _ = J.dualZeta s W (J.twistWhit χ W') :=
            J.dualZeta_twist_shift s π σ χ W W'
      _ = J.mul (J.gamma s π (J.twist σ χ) ψ) (J.zeta s W (J.twistWhit χ W')) :=
            J.func_eq s π (J.twist σ χ) ψ W (J.twistWhit χ W')
      _ = J.mul (J.gamma s π (J.twist σ χ) ψ) (J.zeta s (J.twistWhit χ W) W') := by
            rw [J.zeta_twist_shift s π σ χ W W']
  exact J.mul_right_cancel _ _ _ h_nz h_eq

private theorem wd_tensor_shift (L : LocalLanglandsGamma) (a b c : L.WDRep) :
    L.WDIso (L.tensor (L.tensor a c) b) (L.tensor a (L.tensor b c)) :=
  L.iso_trans (L.tensor_assoc a c b) (L.tensor_congr (L.iso_refl a) (L.tensor_comm c b))

private theorem llc_twist_shift (L : LocalLanglandsGamma) {n m : Nat} (s : L.Complex)
    (π : L.Rep n) (σ : L.Rep m) (χ : L.Char) (ψ : L.AddChar) :
    L.L s (L.twist π χ) σ = L.L s π (L.twist σ χ) ∧
    L.eps s (L.twist π χ) σ ψ = L.eps s π (L.twist σ χ) ψ ∧
    L.gamma s (L.twist π χ) σ ψ = L.gamma s π (L.twist σ χ) ψ := by
  have h_iso :
      L.WDIso (L.tensor (L.llc (L.twist π χ)) (L.llc σ))
              (L.tensor (L.llc π) (L.llc (L.twist σ χ))) :=
    L.iso_trans
      (L.tensor_congr (L.llc_twist π χ) (L.iso_refl (L.llc σ)))
      (L.iso_trans
        (wd_tensor_shift L (L.llc π) (L.llc σ) (L.charWD χ))
        (L.tensor_congr (L.iso_refl (L.llc π)) (L.iso_symm (L.llc_twist σ χ))))
  have h_dual_iso :
      L.WDIso (L.tensor (L.llc (L.dual (L.twist π χ))) (L.llc (L.dual σ)))
              (L.tensor (L.llc (L.dual π)) (L.llc (L.dual (L.twist σ χ)))) :=
    L.iso_trans
      (L.tensor_congr (L.llc_dual_twist π χ) (L.llc_dual σ))
      (L.iso_trans
        (wd_tensor_shift L (L.wdDual (L.llc π)) (L.wdDual (L.llc σ)) (L.charWD (L.charInv χ)))
        (L.tensor_congr (L.iso_symm (L.llc_dual π)) (L.iso_symm (L.llc_dual_twist σ χ))))
  have hL : L.L s (L.twist π χ) σ = L.L s π (L.twist σ χ) := by
    rw [L.L_eq, L.L_eq]
    exact L.L_wd_iso s h_iso
  have hEps : L.eps s (L.twist π χ) σ ψ = L.eps s π (L.twist σ χ) ψ := by
    rw [L.eps_eq, L.eps_eq]
    exact L.eps_wd_iso s ψ h_iso
  have hL_dual :
      L.L (L.oneMinus s) (L.dual (L.twist π χ)) (L.dual σ) =
      L.L (L.oneMinus s) (L.dual π) (L.dual (L.twist σ χ)) := by
    rw [L.L_eq, L.L_eq]
    exact L.L_wd_iso (L.oneMinus s) h_dual_iso
  refine ⟨hL, hEps, ?_⟩
  rw [L.gamma_def, L.gamma_def, hEps, hL_dual, hL]

private theorem jpss_double_and_inv_twist (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
    (π : J.Rep n) (σ : J.Rep m) (χ₁ χ₂ : J.Char) (ψ : J.AddChar) :
    J.gamma s (J.twist π χ₁) (J.twist σ χ₂) ψ =
      J.gamma s (J.twist π (J.charMul χ₁ χ₂)) σ ψ ∧
    J.gamma s (J.twist π χ₁) (J.twist σ (J.charInv χ₁)) ψ = J.gamma s π σ ψ := by
  have h_double :
      ∀ c : J.Char,
        J.gamma s (J.twist π χ₁) (J.twist σ c) ψ =
        J.gamma s (J.twist π (J.charMul χ₁ c)) σ ψ := by
    intro c
    rw [← jpss_twist_shift J s (J.twist π χ₁) σ c ψ, J.twist_mul]
  refine ⟨h_double χ₂, ?_⟩
  rw [h_double (J.charInv χ₁), J.charMul_inv_right, J.twist_one]

end OMA.S_mo_486469.Proof

theorem OMA.solution : type_of% @OMA.S_mo_486469.main :=
  ⟨fun J _ _ s π σ χ ψ => OMA.S_mo_486469.Proof.jpss_twist_shift J s π σ χ ψ,
   fun L _ _ s π σ χ ψ => OMA.S_mo_486469.Proof.llc_twist_shift L s π σ χ ψ,
   fun J _ _ s π σ χ₁ χ₂ ψ => OMA.S_mo_486469.Proof.jpss_double_and_inv_twist J s π σ χ₁ χ₂ ψ⟩
