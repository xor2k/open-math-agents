import OMAStatements.S_mo_482481

open Matrix Module Polynomial

namespace OMA

private abbrev commutator {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    Module.End R (Matrix ι ι R) :=
  LinearMap.mulLeft R A - LinearMap.mulRight R A

private noncomputable def commutatorMatrix {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix (ι × ι) (ι × ι) R :=
  LinearMap.toMatrix (Matrix.stdBasis R ι ι) (Matrix.stdBasis R ι ι) (commutator A)

private theorem commutatorMatrix_apply {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (i j : ι × ι) :
    commutatorMatrix A i j =
      (if i.2 = j.2 then A i.1 j.1 else 0) - (if i.1 = j.1 then A j.2 i.2 else 0) := by
  have repr (M : Matrix ι ι R) :
      (Matrix.stdBasis R ι ι).repr M i = M i.1 i.2 := by
    simp [Matrix.stdBasis]
  obtain ⟨i, k⟩ := i
  obtain ⟨j, l⟩ := j
  rw [commutatorMatrix, LinearMap.toMatrix_apply, repr, Matrix.stdBasis_eq_single]
  change (A * Matrix.single j l 1 : Matrix ι ι R) i k -
    (Matrix.single j l 1 * A : Matrix ι ι R) i k = _
  by_cases h : i = j <;> by_cases h' : k = l <;>
    simp [h, h', Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem commutator_charpoly_map {F K : Type*} [Field F] [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : F →+* K) (A : Matrix ι ι F) :
    (commutator A).charpoly.map f = (commutator (A.map f)).charpoly := by
  have h : (commutatorMatrix A).map f = commutatorMatrix (A.map f) := by
    ext i j : 1
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
      simp [commutatorMatrix_apply, h₁, h₂]
  rw [← LinearMap.charpoly_toMatrix (commutator A) (Matrix.stdBasis F ι ι)]
  change (commutatorMatrix A).charpoly.map f = _
  rw [← Matrix.charpoly_map, h]
  exact LinearMap.charpoly_toMatrix _ _

private theorem commutator_charpoly_conj {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : (Matrix ι ι K)ˣ) (A : Matrix ι ι K) :
    (commutator (P.val * A * (P⁻¹).val)).charpoly = (commutator A).charpoly := by
  let e := (P.mulLeftLinearEquiv K _).trans (P⁻¹.mulRightLinearEquiv K)
  have h : e.conj (commutator A) = commutator (P.val * A * (P⁻¹).val) := by
    ext M : 1
    change P.val * (A * ((P⁻¹).val * (M * P.val)) - ((P⁻¹).val * (M * P.val)) * A) *
      (P⁻¹).val = (P.val * A * (P⁻¹).val) * M - M * (P.val * A * (P⁻¹).val)
    simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]
  rw [← h, LinearEquiv.charpoly_conj]

private theorem commutator_charpoly_upper {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [LinearOrder ι] (T : Matrix ι ι K) (hT : T.IsUpperTriangular) :
    (commutator T).charpoly = ∏ i, ∏ j, (X - C (T i i - T j j)) := by
  -- The second coordinate is reversed: right multiplication acts by the transpose.
  let e : (ι × ι) ≃ (ι ×ₗ ιᵒᵈ) :=
    (Equiv.prodCongr (Equiv.refl ι) OrderDual.toDual).trans toLex
  let M := Matrix.reindex e e (commutatorMatrix T)
  have hlex (a b : ι × ι) : e a < e b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ b.2 < a.2 :=
    Prod.Lex.toLex_lt_toLex (x := (a.1, OrderDual.toDual a.2))
      (y := (b.1, OrderDual.toDual b.2))
  have hM : M.IsUpperTriangular := by
    intro i j hij
    have h := (hlex (e.symm j) (e.symm i)).mp (by simpa using hij)
    change commutatorMatrix T (e.symm i) (e.symm j) = 0
    rw [commutatorMatrix_apply]
    rcases h with h | ⟨h, h'⟩
    · simp [hT h, (ne_of_lt h).symm]
    · simp [h.symm, hT h', ne_of_lt h']
  rw [← LinearMap.charpoly_toMatrix (commutator T) (Matrix.stdBasis K ι ι)]
  change (commutatorMatrix T).charpoly = _
  rw [← Matrix.charpoly_reindex e (commutatorMatrix T)]
  change M.charpoly = _
  rw [Matrix.charpoly_of_isUpperTriangular M hM,
    ← Fintype.prod_prod_type' (fun i j => X - C (T i i - T j j))]
  refine (e.prod_comp (fun i => X - C (M i i))).symm.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  simp [M, commutatorMatrix_apply]

private theorem exists_upper_conj {K : Type*} [Field K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      (P.val * A * (P⁻¹).val).IsUpperTriangular ∧
        ∀ i, (P.val * A * (P⁻¹).val : Matrix (Fin n) (Fin n) K) i i = ev i := by
  classical
  induction n with
  | zero =>
      refine ⟨1, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      -- Use an eigenvector for the first root, then pass to the quotient by its span.
      let f : Module.End K (Fin (n + 1) → K) := A.toLin'
      have heigen : f.HasEigenvalue (ev 0) := by
        have hf : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hf, h, Polynomial.isRoot_prod]
        exact ⟨0, Finset.mem_univ _, by simp [Polynomial.IsRoot]⟩
      obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
      let b₀ := Pi.basisFun K (Fin (n + 1))
      have hv' : LinearIndepOn K id {v} := (linearIndepOn_singleton_iff K).mpr hv.2
      let vIndex : hv'.extend (Set.subset_univ _) :=
        ⟨v, hv'.subset_extend _ (Set.mem_singleton v)⟩
      let b' := Basis.extend hv'
      let e₀ := b₀.indexEquiv b'
      let e₁ := (Equiv.swap 0 (e₀.symm vIndex)).trans e₀
      let b := b'.reindex e₁.symm
      have hb₀ : b 0 = v := by
        simp [b, e₁, b', vIndex]
      let P : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ :=
        ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀,
          b₀.toMatrix_mul_toMatrix_flip b⟩
      have hP : P.val * A * (P⁻¹).val = LinearMap.toMatrix b b f := by
        change b.toMatrix b₀ * A * b₀.toMatrix b = _
        have hf : LinearMap.toMatrix b₀ b₀ f = A := by
          simp [f, b₀]
        rw [← hf]
        exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b₀ b b₀ f
      have hcol (i : Fin (n + 1)) :
          (P.val * A * (P⁻¹).val : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i 0 =
            if i = 0 then ev 0 else 0 := by
        rw [hP, LinearMap.toMatrix_apply, hb₀, hv.apply_eq_smul, ← hb₀]
        by_cases hi : i = 0 <;> simp [hi, Basis.repr_self]
      let e : Fin (n + 1) ≃ PUnit.{1} ⊕ Fin n :=
        (finSuccEquiv n).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _))
      have e_zero : e 0 = Sum.inl PUnit.unit := by simp [e]
      have e_succ (i : Fin n) : e i.succ = Sum.inr i := by simp [e]
      let E := Matrix.reindexRingEquiv K e
      let B := E (P.val * A * (P⁻¹).val)
      let D := B.toBlocks₂₂
      let V := B.toBlocks₁₂
      let H : Matrix PUnit.{1} PUnit.{1} K := Matrix.of fun _ _ => ev 0
      have hB : B = Matrix.fromBlocks H V 0 D := by
        have hleft (i : Fin (n + 1)) : B (e i) (Sum.inl PUnit.unit) =
            if i = 0 then ev 0 else 0 := by
          rw [← e_zero]
          change (P.val * A * (P⁻¹).val : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
            (e.symm (e i)) (e.symm (e 0)) = _
          simpa using hcol i
        have h₁₁ : B.toBlocks₁₁ = H := by
          ext ⟨⟩ ⟨⟩ : 1
          simpa [e_zero, H, Matrix.toBlocks₁₁] using hleft 0
        have h₂₁ : B.toBlocks₂₁ = 0 := by
          ext i ⟨⟩ : 1
          simpa [e_succ, Matrix.toBlocks₂₁] using hleft i.succ
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks B, h₁₁, h₂₁]
      have hH : H.charpoly = X - C (ev 0) := by
        simp [Matrix.charpoly, Matrix.det_unique, H]
      have hD : D.charpoly = ∏ i : Fin n, (X - C (ev i.succ)) := by
        have hchar : B.charpoly = A.charpoly := by
          change (Matrix.reindex e e (P.val * A * (P⁻¹).val)).charpoly = _
          rw [Matrix.charpoly_reindex, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
        rw [hB, Matrix.charpoly_fromBlocks_zero₂₁, hH, h, Fin.prod_univ_succ] at hchar
        exact mul_left_cancel₀ (X_sub_C_ne_zero _) hchar
      obtain ⟨U, hU, hdiag⟩ := ih D (ev ∘ Fin.succ) hD
      let Q : (Matrix (PUnit.{1} ⊕ Fin n) (PUnit.{1} ⊕ Fin n) K)ˣ :=
        ⟨Matrix.fromBlocks 1 0 0 U.val, Matrix.fromBlocks 1 0 0 (U⁻¹).val,
          by simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add, Units.mul_inv, Matrix.fromBlocks_one],
          by simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add, Units.inv_mul, Matrix.fromBlocks_one]⟩
      let Q' := Units.map E.symm.toMonoidHom Q
      let T := (Q' * P).val * A * ((Q' * P)⁻¹).val
      let S := Matrix.fromBlocks H (V * (U⁻¹).val) 0 (U.val * D * (U⁻¹).val)
      have hT : E T = S := by
        have hQ' : E Q'.val = Q.val := E.apply_symm_apply _
        have hQ'inv : E (Q'⁻¹).val = (Q⁻¹).val := E.apply_symm_apply _
        calc
          E T = E (Q'.val * (P.val * A * (P⁻¹).val) * (Q'⁻¹).val) := by
            simp only [T, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
          _ = Q.val * B * (Q⁻¹).val := by rw [map_mul, map_mul, hQ', hQ'inv]
          _ = _ := by
            change Matrix.fromBlocks 1 0 0 U.val * B * Matrix.fromBlocks 1 0 0 (U⁻¹).val = S
            rw [hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
            simp [S]
      have hentry (i j : Fin (n + 1)) : T i j = S (e i) (e j) := by
        rw [← hT]
        change T i j = T (e.symm (e i)) (e.symm (e j))
        simp
      refine ⟨Q' * P, ?_, ?_⟩
      · change T.IsUpperTriangular
        intro i j hij
        change j < i at hij
        rw [hentry]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact (Fin.not_lt_zero _ hij).elim
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp [S, e_succ, e_zero]
        · simpa [S, e_succ] using hU (Fin.succ_lt_succ_iff.mp hij)
      · change ∀ i, T i i = ev i
        intro i
        rw [hentry]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · simp [S, e_zero, H]
        · simpa [S, e_succ, Function.comp_apply] using hdiag i

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  let B := A.map (algebraMap F K)
  have hB : B.charpoly = ∏ i, (X - C (ev i)) :=
    (Matrix.charpoly_map A (algebraMap F K)).trans h
  obtain ⟨P, hP, hdiag⟩ := OMA.exists_upper_conj n B ev hB
  change (OMA.commutator A).charpoly.map (algebraMap F K) = _
  rw [OMA.commutator_charpoly_map, ← OMA.commutator_charpoly_conj P B,
    OMA.commutator_charpoly_upper _ hP]
  simp_rw [hdiag]
