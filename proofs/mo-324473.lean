import OMAStatements.S_mo_324473

open scoped TensorProduct
open OMA.S_mo_324473
open TensorProduct

namespace DualProof

variable {R Γ M : Type} [CommRing R] [Ring Γ] [Algebra R Γ]
  [AddCommGroup M] [Module R M]

def slice (f : M →ₗ[R] R) : Γ ⊗[R] M →ₗ[R] Γ :=
  (TensorProduct.rid R Γ).toLinearMap.comp (f.lTensor Γ)

lemma counitSlice (ε : Γ →ₐ[R] R) (f : M →ₗ[R] R) (t : Γ ⊗[R] M) :
    ε (slice f t) = f (TensorProduct.lid R M (ε.toLinearMap.rTensor M t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a m => simp [slice, mul_comm]

def contract (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) :
    Γ ⊗[R] (Γ ⊗[R] M) →ₗ[R] Γ :=
  (mulLin R Γ).comp ((χ.comp (slice f)).lTensor Γ)

lemma contractAssoc (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R)
    (t : Γ ⊗[R] Γ) (m : M) :
    contract χ f (TensorProduct.assoc R Γ Γ M (t ⊗ₜ[R] m)) =
      f m • mulLin R Γ (χ.lTensor Γ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [add_tmul, ha, hb, smul_add]
  | tmul a b => simp [contract, slice, mulLin]

lemma contractDelta (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ)
    (χ : Γ →ₗ[R] Γ) (h : IsHopfAntipode R Γ ε Δ χ)
    (f : M →ₗ[R] R) (t : Γ ⊗[R] M) :
    contract χ f (TensorProduct.assoc R Γ Γ M (Δ.rTensor M t)) =
      f (TensorProduct.lid R M (ε.toLinearMap.rTensor M t)) • (1 : Γ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_smul]
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, contractAssoc, h.1]
    simp [smul_smul, mul_comm]

variable {k : ℕ} (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R))

def dual (ρ : M →ₗ[R] Γ ⊗[R] M) (χ : Γ →ₗ[R] Γ) :
    (M →ₗ[R] R) →ₗ[R] Γ ⊗[R] (M →ₗ[R] R) where
  toFun f := ∑ i, χ (slice f (ρ (e i))) ⊗ₜ[R] φ i
  map_add' f g := by
    simp [slice, LinearMap.lTensor_add, add_tmul, Finset.sum_add_distrib]
  map_smul' r f := by
    change _ = (r • (LinearMap.id : Module.End R (Γ ⊗[R] (M →ₗ[R] R)))) (∑ i, χ (slice f (ρ (e i))) ⊗ₜ[R] φ i)
    rw [map_sum]
    simp [slice, LinearMap.lTensor_smul, smul_tmul']

lemma pair (ρ : M →ₗ[R] Γ ⊗[R] M) (χ : Γ →ₗ[R] Γ)
    (hb : IsDualBasis R M k e φ) (f : M →ₗ[R] R) (t : Γ ⊗[R] M) :
    evalPairΓ R Γ M (dual e φ ρ χ f) t =
      contract χ f (ρ.lTensor Γ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb' => simp [ha, hb']
  | tmul a m =>
    rw [LinearMap.lTensor_tmul, show ρ m = ∑ i, φ i m • ρ (e i) by
      simpa only [map_sum, map_smul] using (congrArg ρ (hb m)).symm]
    change evalPairΓ R Γ M (∑ i, χ (slice f (ρ (e i))) ⊗ₜ[R] φ i) _ = _
    simp [evalPairΓ, evalPairAt, contract, mulLin, LinearMap.sum_apply,
      tmul_sum]

lemma expandDual (hb : IsDualBasis R M k e φ) (f : M →ₗ[R] R) :
    ∑ i, f (e i) • φ i = f := by
  ext m
  simpa [LinearMap.sum_apply, mul_comm] using congrArg f (hb m)

variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

def back (t : A ⊗[R] B) : (A →ₗ[R] R) →ₗ[R] B where
  toFun f := TensorProduct.lid R B (f.rTensor B t)
  map_add' f g := by simp [LinearMap.rTensor_add]
  map_smul' r f := by simp [LinearMap.rTensor_smul]

lemma back_apply (t : A ⊗[R] B) (f : A →ₗ[R] R) :
    back t f = TensorProduct.lid R B (f.rTensor B t) := rfl

def equivDual (ev : B ⊗[R] A →ₗ[R] R) (co : R →ₗ[R] A ⊗[R] B)
    (h : IsDualPair R A B ev co) : B ≃ₗ[R] (A →ₗ[R] R) :=
  LinearEquiv.ofLinearMap (TensorProduct.curry ev) (back (co 1))
    (by
      ext f a
      have ha := LinearMap.congr_fun h.2 a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
        LinearMap.rTensor_tmul, LinearMap.id_apply] at ha
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← congrArg f ha, back_apply]
      generalize co 1 = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x b => simp [TensorProduct.curry_apply, mul_comm]
      | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy])
    (by
      ext b
      have hb := LinearMap.congr_fun h.1 b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
        LinearMap.lTensor_tmul, LinearMap.id_apply] at hb
      rw [LinearMap.comp_apply, LinearMap.id_apply, back_apply]
      refine Eq.trans ?_ hb
      generalize co 1 = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [TensorProduct.curry_apply]
      | add x y hx hy => simp [tmul_add, hx, hy])

end DualProof
open DualProof

theorem OMA.solution : type_of% @OMA.S_mo_324473.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R Γ M _ _ _ _ _ ε Δ χ ρ k e φ h hc ha hb
    refine ⟨dual e φ ρ χ, ?_, ?_, ?_, ?_⟩
    · intro f
      change TensorProduct.lid R _ (ε.toLinearMap.rTensor _
        (∑ i, χ (slice f (ρ (e i))) ⊗ₜ[R] φ i)) = f
      simp [h.2, counitSlice, show ∀ x, TensorProduct.lid R M
        (ε.toLinearMap.rTensor M (ρ x)) = x from hc, expandDual e φ hb]
    · intro f x
      rw [pair e φ ρ χ hb, ← ha x, LinearEquiv.coe_coe,
        contractDelta ε Δ χ h, hc x]
    · apply LinearMap.ext
      intro f
      simpa [leftTriangle, coevLin, evalLin, tmul_sum] using expandDual e φ hb f
    · apply LinearMap.ext
      intro x
      simpa [rightTriangle, coevLin, evalLin, sum_tmul] using hb x
  · intro R A B₁ B₂ _ _ _ _ _ _ _ ev₁ co₁ ev₂ co₂ h₁ h₂
    exact ⟨(equivDual ev₁ co₁ h₁).trans (equivDual ev₂ co₂ h₂).symm⟩
  · intro M _ p hp ht f
    ext x
    have hz : (p : ℤ) * f x = 0 := by
      simpa only [map_smul, smul_eq_mul, map_zero] using congrArg f (ht x)
    exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hp.ne')
  · intro p hp
    refine ⟨LinearMap.id, fun h he => ?_⟩
    have hd : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by
      refine ⟨h 1, ?_⟩
      simpa using LinearMap.congr_fun he 1
    exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd))
