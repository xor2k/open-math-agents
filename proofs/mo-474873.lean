import OMAStatements.S_mo_474873

open Matrix Module
open scoped Matrix Kronecker InnerProductSpace

namespace OMA.S_mo_474873

private theorem tensor_to_units {d m N : ℕ} {A : Fin N → Mat (Fin d × Fin m)}
    (h : HasTensorForm A) : HasMatrixUnits A := by
  classical
  obtain ⟨U, hU, hU', B, _, hB⟩ := h
  let S (a b : Fin m) : Mat (Fin m) := Matrix.single a b 1
  let F (a b : Fin m) : Mat (Fin d × Fin m) := (1 : Mat (Fin d)) ⊗ₖ S a b
  let C (X : Mat (Fin d × Fin m)) := U.conjTranspose * X * U
  have hC (X Y : Mat (Fin d × Fin m)) : C X * C Y = C (X * Y) := by
    simp only [C, mul_assoc]
    rw [← mul_assoc U U.conjTranspose, hU, one_mul]
  have hF (a b c e : Fin m) : F a b * F c e = if b = c then F a e else 0 := by
    change ((1 : Mat (Fin d)) ⊗ₖ S a b) * (1 ⊗ₖ S c e) = _
    rw [← Matrix.mul_kronecker_mul, one_mul]
    by_cases hbc : b = c
    · subst c
      simp [F, S, Matrix.single_mul_single_same]
    · simp [F, S, hbc, Matrix.single_mul_single_of_ne]
  have hFa (a b : Fin m) : (F a b).conjTranspose = F b a := by
    change ((1 : Mat (Fin d)) ⊗ₖ S a b).conjTranspose = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp [F, S, Matrix.conjTranspose_single]
  have hFs : (∑ a, F a a) = 1 := by
    let L : Mat (Fin m) →ₗ[ℂ] Mat (Fin d × Fin m) :=
      Matrix.kroneckerMapBilinear (LinearMap.mul ℂ ℂ)
      (1 : Mat (Fin d))
    change (∑ a, L (S a a)) = 1
    rw [← map_sum]
    change (1 : Mat (Fin d)) ⊗ₖ (∑ a, S a a) = 1
    rw [show (∑ a, S a a) = 1 from Matrix.sum_single_one, Matrix.one_kronecker_one]
  have hFcomm (i : Fin N) (a b : Fin m) :
      F a b * (U * A i * U.conjTranspose) = (U * A i * U.conjTranspose) * F a b := by
    rw [hB i]
    change (1 ⊗ₖ S a b) * (B i ⊗ₖ 1) = (B i ⊗ₖ 1) * (1 ⊗ₖ S a b)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hCA (i : Fin N) : C (U * A i * U.conjTranspose) = A i := by
    simp only [C, mul_assoc]
    rw [← mul_assoc U.conjTranspose U, hU', one_mul, mul_one]
  refine ⟨fun a b => C (F a b), ?_, ?_, ?_, ?_⟩
  · intro a b c e
    rw [hC, hF]
    split <;> simp [C]
  · intro a b
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hFa, mul_assoc]
  · change (∑ a, U.conjTranspose * F a a * U) = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, hFs, mul_one, hU']
  · intro i a b
    rw [← hCA i, hC, hC, hFcomm]

private theorem units_to_tensor {d m N : ℕ} {A : Fin N → Mat (Fin d × Fin m)}
    (hm : 0 < m) (hA : ∀ i, (A i).conjTranspose = A i)
    (h : HasMatrixUnits A) : HasTensorForm A := by
  classical
  obtain ⟨E, hmul, hadj, hsum, hcomm⟩ := h
  let I := Fin d × Fin m
  let V := EuclideanSpace ℂ I
  let b₀ := EuclideanSpace.basisFun I ℂ
  let T := (LinearMap.toMatrixOrthonormal b₀).symm
  let P (a b : Fin m) : Module.End ℂ V := T (E a b)
  let L (i : Fin N) : Module.End ℂ V := T (A i)
  have hP (a b c e : Fin m) (x : V) :
      P a b (P c e x) = if b = c then P a e x else 0 := by
    change (P a b * P c e) x = _
    rw [show P a b * P c e = T (E a b * E c e) from (map_mul T _ _).symm,
      hmul]
    split <;> simp [P]
  have hPadj (a b : Fin m) : (P a b).adjoint = P b a := by
    change star (T (E a b)) = T (E b a)
    rw [← map_star]
    exact congrArg T (hadj a b)
  have hPsum (x : V) : (∑ a, P a a x) = x := by
    have hs : (∑ a, P a a) = 1 := by
      change (∑ a, T (E a a)) = 1
      rw [← map_sum, hsum, map_one]
    rw [← LinearMap.sum_apply, hs, Module.End.one_apply]
  have hPL (i : Fin N) (a b : Fin m) (x : V) :
      P a b (L i x) = L i (P a b x) := by
    change (P a b * L i) x = (L i * P a b) x
    simp only [P, L, ← map_mul, hcomm]
  let o : Fin m := ⟨0, hm⟩
  let W := LinearMap.range (P o o)
  let k := finrank ℂ W
  let w : OrthonormalBasis (Fin k) ℂ W := stdOrthonormalBasis ℂ W
  have hw (x : W) : P o o (x : V) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, hP]
    simp
  -- The off-diagonal units transport the basis of one range to all diagonal ranges.
  let v (p : Fin k × Fin m) : V := P p.2 o (w p.1 : V)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨r, a⟩ ⟨s, b⟩
    change ⟪P a o (w r : V), P b o (w s : V)⟫_ℂ = _
    rw [← LinearMap.adjoint_inner_right, hPadj, hP]
    by_cases hab : a = b
    · subst b
      simpa [hw] using (orthonormal_iff_ite.mp w.orthonormal r s)
    · simp [hab]
  have hvspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    rw [← hPsum x]
    apply Submodule.sum_mem
    intro a _
    let y : W := ⟨P o a x, ⟨P o a x, by simp [hP]⟩⟩
    have hya : P a o (y : V) = P a a x := by
      change P a o (P o a x) = _
      simp [hP]
    rw [← hya, ← w.sum_repr y]
    change P a o (W.subtype (∑ r, w.repr y r • w r)) ∈ _
    rw [map_sum, map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, a), rfl⟩)
  let bv := OrthonormalBasis.mk hv hvspan
  have hk : k = d := by
    have hc : d * m = k * m := by
      simpa [V, I, finrank_euclideanSpace] using Module.finrank_eq_card_basis bv.toBasis
    exact (Nat.eq_of_mul_eq_mul_right hm hc).symm
  let b := bv.reindex (Equiv.prodCongr (finCongr hk) (Equiv.refl (Fin m)))
  have hb (r : Fin d) (a : Fin m) : b (r, a) = P a o (w ((finCongr hk).symm r) : V) := by
    simp [b, bv, v, OrthonormalBasis.coe_reindex, OrthonormalBasis.coe_mk]
  let U : Mat I := b.toBasis.toMatrix b₀.toBasis
  have hU : U * U.conjTranspose = 1 := b.toMatrix_orthonormalBasis_self_mul_conjTranspose b₀
  have hU' : U.conjTranspose * U = 1 := b.toMatrix_orthonormalBasis_conjTranspose_mul_self b₀
  let C (i : Fin N) : Mat I := LinearMap.toMatrixOrthonormal b (L i)
  have hC (i : Fin N) : U * A i * U.conjTranspose = C i := by
    have hflip : U.conjTranspose = b₀.toBasis.toMatrix b.toBasis := by
      calc
        U.conjTranspose = U.conjTranspose * 1 := (mul_one _).symm
        _ = U.conjTranspose * (U * b₀.toBasis.toMatrix b.toBasis) := by
          rw [show U * b₀.toBasis.toMatrix b.toBasis = 1 from
            b.toBasis.toMatrix_mul_toMatrix_flip b₀.toBasis]
        _ = b₀.toBasis.toMatrix b.toBasis := by rw [← mul_assoc, hU', one_mul]
    have hL : LinearMap.toMatrix b₀.toBasis b₀.toBasis (L i) = A i :=
      (LinearMap.toMatrixOrthonormal b₀).apply_symm_apply (A i)
    rw [hflip, ← hL]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
  let B (i : Fin N) : Mat (Fin d) := fun r s => C i (r, o) (s, o)
  have hentry (i : Fin N) (r s : Fin d) (a b' : Fin m) :
      C i (r, a) (s, b') =
        if a = b' then
          ⟪(w ((finCongr hk).symm r) : V), L i (w ((finCongr hk).symm s) : V)⟫_ℂ
        else 0 := by
    rw [show C i (r, a) (s, b') = ⟪b (r, a), L i (b (s, b'))⟫_ℂ from
      LinearMap.toMatrixOrthonormal_apply_apply b (L i) _ _, hb, hb, ← hPL,
      ← LinearMap.adjoint_inner_right, hPadj, hP]
    split
    · rw [hPL, hw]
    · simp
  refine ⟨U, hU, hU', B, ?_, ?_⟩
  · intro i
    have hherm : (C i).conjTranspose = C i := by
      rw [← hC i]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA, mul_assoc]
    exact Matrix.ext fun r s => congrFun (congrFun hherm (r, o)) (s, o)
  · intro i
    rw [hC]
    ext ⟨r, a⟩ ⟨s, b'⟩
    rw [show Matrix.kronecker (B i) (1 : Mat (Fin m)) (r, a) (s, b') =
        B i r s * (1 : Mat (Fin m)) a b' from rfl, Matrix.one_apply, hentry]
    simp only [B, hentry]
    split <;> simp

end OMA.S_mo_474873

theorem OMA.solution : type_of% @OMA.S_mo_474873.main := by
  intro d m N A _ hm hA
  exact ⟨OMA.S_mo_474873.tensor_to_units, OMA.S_mo_474873.units_to_tensor hm hA⟩
