import OMAStatements.S_mo_392102

open Module
open scoped TensorProduct Matrix

private lemma evaluateAll_tmul {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (r : R) (s : S) (i : Fin d) :
    OMA.S_mo_392102.evaluateAll b σ (r ⊗ₜ[ℤ] s) i = σ i s * r := by
  let f : S →ₗ[ℤ] R :=
    { toFun := fun s => OMA.S_mo_392102.evaluateAll b σ (r ⊗ₜ[ℤ] s) i
      map_add' := fun s₁ s₂ => by
        rw [TensorProduct.tmul_add, map_add, Pi.add_apply]
      map_smul' := fun n s => by
        rw [RingHom.id_apply, TensorProduct.tmul_smul, map_zsmul, Pi.smul_apply] }
  let g : S →ₗ[ℤ] R :=
    { toFun := fun s => σ i s * r
      map_add' := fun s₁ s₂ => by
        rw [map_add, add_mul]
      map_smul' := fun n s => by
        rw [RingHom.id_apply, zsmul_eq_mul, map_mul, map_intCast, mul_assoc,
          ← zsmul_eq_mul] }
  change f s = g s
  have hfg : f = g := by
    apply b.ext
    intro j
    change OMA.S_mo_392102.evaluateAll b σ (r ⊗ₜ[ℤ] b j) i = σ i (b j) * r
    have htmul : r ⊗ₜ[ℤ] b j = r • (b.baseChange R j) := by
      rw [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul, Pi.smul_apply, smul_eq_mul,
      OMA.S_mo_392102.evaluateAll, Basis.constr_basis, mul_comm]
  rw [hfg]

private lemma evaluateAll_eq_mulVec {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (x : R ⊗[ℤ] S) :
    OMA.S_mo_392102.evaluateAll b σ x =
      (OMA.S_mo_392102.embeddingMatrix b σ) *ᵥ ((b.baseChange R).repr x) := by
  ext i
  have hx : x = ∑ j, ((b.baseChange R).repr x j) • (b.baseChange R j) :=
    ((b.baseChange R).sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    OMA.S_mo_392102.evaluateAll, Basis.constr_basis,
    Matrix.mulVec, dotProduct, OMA.S_mo_392102.embeddingMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  refine ⟨fun r s i => evaluateAll_tmul b σ r s i, fun hdet y => ?_⟩
  set A := OMA.S_mo_392102.embeddingMatrix b σ
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [evaluateAll_eq_mulVec b σ x, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right A.det _
  · intro hy
    choose v hv using hy
    have hv' : A.adjugate *ᵥ y = A.det • v := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, hv i]
    have hmul : A *ᵥ v = y := by
      have h1 : A.det • (A *ᵥ v) = A.det • y := by
        calc
          A.det • (A *ᵥ v) = A *ᵥ (A.det • v) := by rw [Matrix.mulVec_smul]
          _ = A *ᵥ (A.adjugate *ᵥ y) := by rw [hv']
          _ = (A * A.adjugate) *ᵥ y := by rw [Matrix.mulVec_mulVec]
          _ = (A.det • (1 : Matrix (Fin d) (Fin d) R)) *ᵥ y := by rw [Matrix.mul_adjugate]
          _ = A.det • y := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      apply hdet
      exact congr_fun h1 i
    refine ⟨∑ j, v j • (b.baseChange R j), ?_⟩
    rw [evaluateAll_eq_mulVec b σ _, hmul.symm]
    congr 1
    ext j
    simp [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply]
