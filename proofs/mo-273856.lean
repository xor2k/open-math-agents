import OMAStatements.S_mo_273856

open OMA.S_mo_273856

open TensorProduct LaurentPolynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_273856.main := by
  constructor
  · intro hinj
    let R := LaurentPolynomial ℤ
    have h0 : (T 1 : R) ⊗ₜ[ℤ] (1 : R) = (1 : R) ⊗ₜ[ℤ] (T 1 : R) :=
      hinj (by rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul])
    let c : ℤ → R →ₗ[ℤ] ℤ := fun n =>
      (Finsupp.lapply n : (ℤ →₀ ℤ) →ₗ[ℤ] ℤ).comp
        (AddMonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
    let φ : R ⊗[ℤ] R →ₗ[ℤ] ℤ :=
      TensorProduct.lift (((LinearMap.mul ℤ ℤ).comp (c 1)).compl₂ (c 0))
    have h := congrArg φ h0
    have ec : ∀ n m : ℤ, c n (T m) = Finsupp.single m (1 : ℤ) n := fun _ _ => rfl
    have hφ : ∀ a b : R, φ (a ⊗ₜ[ℤ] b) = c 1 a * c 0 b := fun _ _ => rfl
    rw [hφ, hφ, ← T_zero, ec, ec, ec, ec] at h
    simp at h
  · intro X _ _ ⟨n, f, g, h⟩
    let p : Fin (n + 1) → X := fun i => Infinite.natEmbedding X i.val
    have hp : Function.Injective p := fun i j hij =>
      Fin.val_injective ((Infinite.natEmbedding X).injective hij)
    let K := FractionRing (LaurentPolynomial ℤ)
    let ι := algebraMap (LaurentPolynomial ℤ) K
    let F : Matrix (Fin (n + 1)) (Fin n) K := fun a i => ι (f i (p a))
    let G : Matrix (Fin n) (Fin (n + 1)) K := fun i b => ι (g i (p b))
    have hFG : F * G = 1 := by
      ext a b
      have := congrArg ι (h (p a) (p b))
      rw [map_sum] at this
      simp only [map_mul] at this
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine this.symm.trans ?_
      by_cases hab : a = b
      · simp [hab]
      · rw [if_neg hab, if_neg (fun e => hab (hp e)), map_zero]
    have h1 := Matrix.rank_mul_le_left F G
    rw [hFG, Matrix.rank_one] at h1
    have h2 := Matrix.rank_le_width F
    simp at h1
    omega
