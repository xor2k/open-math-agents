import OMAStatements.S_mo_304036

open OMA.S_mo_304036

theorem expand {R : Type} [CommRing R] {n i : ℕ} (M : Matrix (Fin i) (Fin n) R)
    (X : Matrix (Fin n) (Fin i) R) :
    (M * X).det = ∑ f : Fin i → Fin n, (∏ a, M a (f a)) * (X.submatrix f id).det := by
  have h1 : M * X = fun a => ∑ b, M a b • X b := by
    funext a c
    simp [Matrix.mul_apply, Finset.sum_apply]
  change Matrix.detRowAlternating (M * X) = _
  rw [h1]
  change Matrix.detRowAlternating.toMultilinearMap (fun a => ∑ b, M a b • X b) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_304036.main := by
  intro R _ n g h hg hh
  constructor
  · intro H
    set b := h⁻¹ * g with hb
    have hgb : g = h * b := by
      rw [hb, Matrix.mul_nonsing_inv_cancel_left _ _ hh]
    refine ⟨b, ?_, ?_, hgb⟩
    swap
    · rw [hb, Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ hh).mul hg
    intro l j hjl
    have hi : j.val + 1 ≤ n := j.isLt
    obtain ⟨c, hc⟩ := H (j.val + 1) hi
    set e : Fin (j.val + 1) → Fin n := Fin.castLE hi with he
    have key : ∀ J : Fin (j.val + 1) → Fin n,
        (b.submatrix J e).det = (c : R) * ((1 : Matrix (Fin n) (Fin n) R).submatrix J e).det := by
      intro J
      have e1 : b.submatrix J e = (h⁻¹.submatrix J id) * (g.submatrix id e) := by
        rw [hb]
        ext a d
        simp [Matrix.mul_apply]
      have e2 : (1 : Matrix (Fin n) (Fin n) R).submatrix J e
          = (h⁻¹.submatrix J id) * (h.submatrix id e) := by
        rw [← Matrix.nonsing_inv_mul h hh]
        ext a d
        simp [Matrix.mul_apply]
      rw [e1, e2, expand, expand, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      have := hc f
      simp only [OMA.S_mo_304036.pl] at this
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      simp only [Function.id_comp, Function.comp_id]
      rw [this]
      ring
    set A := b.submatrix e e with hA
    have hAdet : A.det = c := by
      have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix e e = 1 :=
        Matrix.submatrix_one e (Fin.castLE_injective hi)
      rw [hA, key e, h1, Matrix.det_one, mul_one]
    set r : Fin (j.val + 1) → R := fun d => b l (e d) with hr
    have hzero : A.transpose.cramer r = 0 := by
      funext k
      rw [Matrix.cramer_transpose_apply]
      have e3 : A.updateRow k r = b.submatrix (Function.update e k l) e := by
        ext a d
        by_cases hak : a = k
        · subst hak
          simp [hr]
        · simp [hA, Matrix.updateRow_ne hak, Function.update_of_ne hak]
      have e4 : ((1 : Matrix (Fin n) (Fin n) R).submatrix (Function.update e k l) e).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero k (fun d => ?_)
        have hne : l ≠ e d := by
          intro hh'
          have h2 : l.val = d.val := by rw [hh']; simp [he]
          have h3 := d.isLt
          have h4 : j.val < l.val := hjl
          omega
        rw [Matrix.submatrix_apply, Function.update_self]
        exact Matrix.one_apply_ne hne
      rw [e3, key, e4, mul_zero]
      rfl
    have h5 := Matrix.mulVec_cramer A.transpose r
    rw [hzero, Matrix.mulVec_zero, Matrix.det_transpose, hAdet] at h5
    have h6 : r = 0 := by
      have h7 := congrArg (fun v => (c⁻¹ : Rˣ).val • v) h5.symm
      simpa [smul_smul] using h7
    have h8 := congrFun h6 (Fin.last j.val)
    have h9 : e (Fin.last j.val) = j := by
      apply Fin.ext
      simp [he]
    simpa [hr, h9] using h8
  · rintro ⟨b, hb, hbd, hgb⟩ i hi
    set e : Fin i → Fin n := Fin.castLE hi with he
    have tri : b.BlockTriangular id := fun l j hjl => hb l j hjl
    have hdet : IsUnit (b.submatrix e e).det := by
      have t2 : (b.submatrix e e).BlockTriangular id :=
        fun a d had => hb (e a) (e d) (show e d < e a from had)
      rw [Matrix.det_of_upperTriangular t2]
      rw [Matrix.det_of_upperTriangular tri, IsUnit.prod_univ_iff] at hbd
      exact IsUnit.prod_univ_iff.2 (fun a : Fin i => hbd (e a))
    refine ⟨hdet.unit, fun I => ?_⟩
    have e1 : g.submatrix I e = h.submatrix I e * b.submatrix e e := by
      rw [hgb]
      ext a d
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective e (Fin.castLE_injective hi) _ _ (fun m hm => ?_) (fun _ => rfl)
      have hmi : i ≤ m.val := by
        by_contra hlt
        exact hm ⟨⟨m.val, by omega⟩, by apply Fin.ext; simp [he]⟩
      have : e d < m := by
        have := d.isLt
        simp only [he, Fin.lt_def, Fin.val_castLE]
        omega
      rw [hb _ _ this, mul_zero]
    simp only [OMA.S_mo_304036.pl, ← he]
    rw [e1, Matrix.det_mul, IsUnit.unit_spec, mul_comm]
