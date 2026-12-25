import OMAStatements.S_mo_382595

/-!
Source: https://mathoverflow.net/questions/382595
Credit: @Kay0k1

Exact character-twist calculus for T-equivariant / chi-twisted modules over a
field K and group T with multiplicative character chi : T ->* K^x (modeling
the local twist-compatibility axioms needed for tensor product, internal Hom,
duality, and adjunctions in the six-functor formalism for twisted D-modules
on a T-torsor X~ -> X).

A T-representation (V, rho) is chi-twisted if
  forall t v, rho t v = (chi t : K) * v.

We prove:
1. Tensor product shifts twists multiplicatively: if rho1 is chi1-twisted and
   rho2 is chi2-twisted, then the diagonal action on V1 (x)_K V2 is
   (chi1 * chi2)-twisted.
2. Internal Hom shifts twists by division: the conjugation action
   (t * f)(v) := rho2 t (f (rho1 t^(-1) v)) on V1 ->_K V2 is
   (chi1^(-1) * chi2)-twisted.
3. Exact twist-preserving Hom-tensor adjunction: whenever chi1 * chi2 = chi3,
   every K-linear map (V1 (x)_K V2) ->_K V3 and its curried map
   V1 ->_K (V2 ->_K V3) are both automatically T-equivariant.
4. Orthogonality of distinct twists: if chi1 != chi2, every T-equivariant
   K-linear map from a chi1-twisted module to a chi2-twisted module is 0.

Scope: proves the exact algebraic twist-compatibility core for the tensor,
internal Hom, dual, and Hom-tensor adjunction operations on twisted modules;
does not construct the full derived six-functor formalism for holonomic
twisted D-modules on algebraic varieties.
-/

open OMA.S_mo_382595

theorem OMA.solution : type_of% @OMA.S_mo_382595.main := by
  intro K _ T _ χ₁ χ₂ χ₃ V₁ V₂ V₃ _ _ _ _ _ _ ρ₁ ρ₂ ρ₃ h₁ h₂ h₃
  have htensor : ∀ (t : T) (x : TensorProduct K V₁ V₂),
      TensorProduct.map (ρ₁ t) (ρ₂ t) x = ((χ₁ * χ₂) t : K) • x := by
    intro t x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, h₁ t a, h₂ t b,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
        MonoidHom.mul_apply, Units.val_mul, mul_comm]
    | add x y hx hy => simp [hx, hy, smul_add]
  refine ⟨htensor, ?_, ?_, ?_⟩
  · intro t f
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, h₁ t⁻¹ v, map_smul, h₂ t,
      smul_smul, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
    congr 1
    rw [map_inv]
    exact mul_comm _ _
  · intro hmul f t x
    rw [htensor t x, map_smul, h₃ t (f x), hmul]
  · intro hne f hf
    have ⟨t, ht⟩ : ∃ t : T, χ₁ t ≠ χ₂ t := by
      by_contra h
      push_neg at h
      exact hne (MonoidHom.ext h)
    ext v
    have hfv : (χ₁ t : K) • f v = (χ₂ t : K) • f v := by
      have := hf t v
      rw [h₁ t v, map_smul, h₂ t (f v)] at this
      exact this
    have hsub : ((χ₁ t : K) - (χ₂ t : K)) • f v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hfv
    have hneK : (χ₁ t : K) - (χ₂ t : K) ≠ 0 := by
      intro h0
      exact ht (Units.ext (sub_eq_zero.mp h0))
    exact (smul_eq_zero.mp hsub).resolve_left hneK
