import OMAStatements.S_mo_140892
open OMA.S_mo_140892

namespace OMA.NormProof

set_option maxHeartbeats 600000 in
lemma basis_apply {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ)
    (hm : 0 < m) (hord : orderOf σ = m) (i : Fin m) :
    letI := actionOfAut σ
    powerBasis σ m hm hord i = (SkewPolynomial.X : SkewPolynomial K) ^ (i : ℕ) := by
  letI := actionOfAut σ
  letI := leftModule σ m hord
  classical
  unfold powerBasis
  simp only [Module.Basis.ofEquivFun, Module.Basis.coe_ofRepr,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  change (∑ j : Fin m, embedPow σ m hord (Finsupp.single i (1 : Polynomial K) j) *
    SkewPolynomial.X ^ (j : ℕ)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

lemma embed_X {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m) :
    letI := actionOfAut σ
    embedPow σ m hord Polynomial.X = (SkewPolynomial.X : SkewPolynomial K) ^ m := by
  letI := actionOfAut σ
  change Polynomial.eval₂ (SkewPolynomial.CRingHom (R := K))
    ((SkewPolynomial.X : SkewPolynomial K) ^ m) Polynomial.X = _
  simp

lemma twist {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m)
    (p : Polynomial K) :
    letI := actionOfAut σ
    SkewPolynomial.X * embedPow σ m hord p =
      embedPow σ m hord (p.map σ.toRingHom) * SkewPolynomial.X := by
  letI := actionOfAut σ
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, left_distrib, right_distrib]
  | monomial n a =>
    have he (a : K) :
        embedPow σ m hord (Polynomial.monomial n a) =
          SkewPolynomial.C a * (SkewPolynomial.X ^ m) ^ n := by
      change Polynomial.eval₂ SkewPolynomial.CRingHom (SkewPolynomial.X ^ m)
        (Polynomial.monomial n a) = _
      rw [Polynomial.eval₂_monomial]
      rfl
    have hc : SkewPolynomial.X * SkewPolynomial.C a = SkewPolynomial.C (σ a) * SkewPolynomial.X := by
      rw [← pow_one (SkewPolynomial.X : SkewPolynomial K), ← SkewPolynomial.monomial_zero_left,
        SkewPolynomial.X_pow_mul_monomial, zero_add, SkewPolynomial.C_mul_X_pow_eq_monomial,
        SkewPolynomial.φ_iterate_apply]
      change SkewPolynomial.monomial 1 ((σ ^ (1 : ℕ)) a) = _
      rw [pow_one]
    rw [Polynomial.map_monomial, he, he, ← mul_assoc, hc, mul_assoc, mul_assoc]
    exact congrArg (fun z => SkewPolynomial.C (σ a) * z)
      (((Commute.refl (SkewPolynomial.X : SkewPolynomial K)).pow_right m).pow_right n).eq

end OMA.NormProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_140892.main := by
  intro K _ σ m hm hord f
  letI := actionOfAut σ
  letI := leftModule σ m hord
  classical
  let b := powerBasis σ m hm hord
  let R := rightMul σ m hord f
  let S := rightMul σ m hord (SkewPolynomial.X : SkewPolynomial K)
  let A := LinearMap.toMatrix b b R
  let P := LinearMap.toMatrix b b S
  have B : ∀ i, b i = (SkewPolynomial.X : SkewPolynomial K) ^ (i : ℕ) :=
    OMA.NormProof.basis_apply σ m hm hord
  have ex (u : SkewPolynomial K) :
      ∑ i : Fin m, embedPow σ m hord (b.repr u i) * b i = u :=
    b.sum_repr u
  let τ : Polynomial K →+* Polynomial K := Polynomial.mapRingHom σ.toRingHom
  have xB (i : Fin m) : SkewPolynomial.X * b i = S (b i) := by
    change SkewPolynomial.X * b i = b i * SkewPolynomial.X
    rw [B]
    exact ((Commute.refl (SkewPolynomial.X : SkewPolynomial K)).pow_right _).eq
  have scalar (p : Polynomial K) (u : SkewPolynomial K) :
      p • u = embedPow σ m hord p * u := rfl
  have coordA (i j : Fin m) : A i j = b.repr (R (b j)) i :=
    LinearMap.toMatrix_apply b b R i j
  have coordP (i j : Fin m) : P i j = b.repr (S (b j)) i :=
    LinearMap.toMatrix_apply b b S i j
  have matrix_eq : P * A.map τ = A * P := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.map_apply]
    have hleft :
        ∑ k : Fin m, τ (A k j) • S (b k) = SkewPolynomial.X * R (b j) := by
      conv_rhs => rw [← ex (R (b j)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [scalar, ← xB, coordA, ← mul_assoc, ← mul_assoc, OMA.NormProof.twist]
      rfl
    have hright :
        ∑ k : Fin m, P k j • R (b k) = R (S (b j)) := by
      calc
        _ = R (∑ k : Fin m, P k j • b k) := by simp only [map_sum, map_smul]
        _ = _ := congrArg R (by simpa only [coordP] using b.sum_repr (S (b j)))
    have heq : SkewPolynomial.X * R (b j) = R (S (b j)) := by
      change SkewPolynomial.X * (b j * f) = S (b j) * f
      rw [← xB, mul_assoc]
    have h := congrArg (fun u => b.repr u i) (hleft.trans (heq.trans hright.symm))
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    simpa only [coordA, coordP, mul_comm] using h
  let T := rightMul σ m hord ((SkewPolynomial.X : SkewPolynomial K) ^ (m - 1))
  have hST : S * T = (Polynomial.X : Polynomial K) • (1 : SkewPolynomial K →ₗ[Polynomial K] SkewPolynomial K) := by
    apply b.ext
    intro i
    change (b i * SkewPolynomial.X ^ (m - 1)) * SkewPolynomial.X =
      embedPow σ m hord Polynomial.X * b i
    rw [OMA.NormProof.embed_X, mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega, B]
    exact (Commute.pow_pow (Commute.refl (SkewPolynomial.X : SkewPolynomial K)) _ _).eq
  have hId : LinearMap.toMatrix b b (1 : SkewPolynomial K →ₗ[Polynomial K] SkewPolynomial K) =
      1 := LinearMap.toMatrix_id b
  have hP : P.det ≠ 0 := by
    intro hzero
    have h : P.det * (LinearMap.toMatrix b b T).det =
        (Polynomial.X : Polynomial K) ^ Fintype.card (Fin m) := by
      simpa only [LinearMap.toMatrix_mul, Matrix.det_mul, map_smul, hId,
        Matrix.det_smul, Matrix.det_one, mul_one] using
        congrArg (fun L => (LinearMap.toMatrix b b L).det) hST
    rw [hzero, zero_mul] at h
    exact (pow_ne_zero _ Polynomial.X_ne_zero) h.symm
  have hnorm : (norm σ m hm hord f).map σ.toRingHom = norm σ m hm hord f := by
    change τ A.det = A.det
    apply mul_left_cancel₀ hP
    have h := congrArg Matrix.det matrix_eq
    rw [Matrix.det_mul, Matrix.det_mul] at h
    have hmap : τ A.det = (A.map τ).det := RingHom.map_det τ A
    rw [← hmap] at h
    simpa only [mul_comm] using h
  refine ⟨?_, ?_⟩
  · intro k
    change σ.toRingHom ((norm σ m hm hord f).coeff k) = _
    simpa only [Polynomial.coeff_map] using
      congrArg (fun p : Polynomial K => p.coeff k) hnorm
  · rw [Subring.mem_center_iff]
    intro u
    let p := norm σ m hm hord f
    change u * embedPow σ m hord p = embedPow σ m hord p * u
    have hx : Commute (embedPow σ m hord p) (SkewPolynomial.X : SkewPolynomial K) := by
      have h := OMA.NormProof.twist σ m hord p
      rw [show p.map σ.toRingHom = p from hnorm] at h
      exact h.symm
    rw [← ex u, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [B]
    have h : Commute p (b.repr u i) := mul_comm _ _
    exact ((h.map (embedPow σ m hord)).mul_right (hx.pow_right _)).eq.symm
