import OMAStatements.S_mo_303976

open OMA.S_mo_303976

lemma mo303976_matrix_ext {A B : M 2 ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  calc
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] := Matrix.eta_fin_two A
    _ = !![B 0 0, B 0 1; B 1 0, B 1 1] := by rw [h00, h01, h10, h11]
    _ = B := (Matrix.eta_fin_two B).symm

def mo303976_complexMatrix (t : ℝ) (z : ℂ) : M 2 ℝ :=
  !![z.re - t * z.im, -((1 + t * t) * z.im); z.im, z.re + t * z.im]

def mo303976_embedding (t : ℝ) : ℂ →ₐ[ℝ] M 2 ℝ where
  toFun := mo303976_complexMatrix t
  map_zero' := by
    apply mo303976_matrix_ext <;> simp [mo303976_complexMatrix]
  map_one' := by
    simp [mo303976_complexMatrix, Matrix.one_fin_two]
  map_add' := by
    intro z w
    apply mo303976_matrix_ext <;>
      simp only [mo303976_complexMatrix, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im] <;>
      ring
  map_mul' := by
    intro z w
    apply mo303976_matrix_ext <;>
      simp only [mo303976_complexMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.mul_re, Complex.mul_im] <;>
      ring
  commutes' := by
    intro r
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
    apply mo303976_matrix_ext <;>
      simp [mo303976_complexMatrix, Complex.coe_algebraMap,
        Matrix.algebraMap_matrix_apply, h01, h10]

def mo303976_positiveDet : Subgroup (M 2 ℝ)ˣ where
  carrier := {g | 0 < Matrix.det (g : M 2 ℝ)}
  one_mem' := by
    change 0 < Matrix.det (1 : M 2 ℝ)
    rw [Matrix.det_one]
    exact zero_lt_one
  mul_mem' := by
    intro a b ha hb
    change 0 < Matrix.det (a : M 2 ℝ) at ha
    change 0 < Matrix.det (b : M 2 ℝ) at hb
    change 0 < Matrix.det ((a : M 2 ℝ) * (b : M 2 ℝ))
    rw [Matrix.det_mul]
    exact mul_pos ha hb
  inv_mem' := by
    intro a ha
    change 0 < Matrix.det (a : M 2 ℝ) at ha
    change 0 < Matrix.det (↑(a⁻¹) : M 2 ℝ)
    have hmul : (a : M 2 ℝ) * (↑(a⁻¹) : M 2 ℝ) = 1 := a.val_inv
    have hdet : Matrix.det (a : M 2 ℝ) * Matrix.det (↑(a⁻¹) : M 2 ℝ) = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one] using
        congrArg (fun A : M 2 ℝ => A.det) hmul
    by_contra! hnonpos
    have h := mul_nonpos_of_nonneg_of_nonpos ha.le hnonpos
    rw [hdet] at h
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) h

lemma mo303976_aut_le_positiveDet (t : ℝ) :
    aut (Set.range (mo303976_embedding t)) ≤ mo303976_positiveDet := by
  intro g hg
  let A : M 2 ℝ := g
  change ∀ X ∈ Set.range (mo303976_embedding t), Commute A X at hg
  have hc := hg (mo303976_embedding t Complex.I) ⟨Complex.I, rfl⟩
  have hI : mo303976_embedding t Complex.I = !![-t, -(1 + t * t); 1, t] := by
    change mo303976_complexMatrix t Complex.I = _
    simp [mo303976_complexMatrix]
  rw [hI] at hc
  have h00 := congrArg (fun X : M 2 ℝ => X 0 0) hc.eq
  have h10 := congrArg (fun X : M 2 ℝ => X 1 0) hc.eq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h00 h10
  have hb : A 0 1 = -(1 + t * t) * A 1 0 := by
    linear_combination h00
  have hd : A 1 1 = A 0 0 + 2 * t * A 1 0 := by
    linear_combination h10
  have hdet : A.det = (A 0 0 + t * A 1 0) ^ 2 + (A 1 0) ^ 2 := by
    rw [Matrix.det_fin_two, hb, hd]
    ring
  have hnonneg : 0 ≤ A.det := by
    rw [hdet]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hne : A.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  change 0 < A.det
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

def mo303976_reflectionMatrix : M 2 ℝ := !![-1, 0; 0, 1]

lemma mo303976_reflection_sq :
    mo303976_reflectionMatrix * mo303976_reflectionMatrix = 1 := by
  calc
    mo303976_reflectionMatrix * mo303976_reflectionMatrix = !![1, 0; 0, 1] := by
      norm_num [mo303976_reflectionMatrix, Matrix.mul_fin_two]
    _ = 1 := Matrix.one_fin_two.symm

def mo303976_reflection : (M 2 ℝ)ˣ where
  val := mo303976_reflectionMatrix
  inv := mo303976_reflectionMatrix
  val_inv := mo303976_reflection_sq
  inv_val := mo303976_reflection_sq

lemma mo303976_reflection_mem :
    mo303976_reflection ∈
      aut (Set.range (mo303976_embedding 0) ∩ Set.range (mo303976_embedding 1)) := by
  change ∀ X ∈ Set.range (mo303976_embedding 0) ∩ Set.range (mo303976_embedding 1),
    Commute mo303976_reflectionMatrix X
  intro X hX
  change (∃ z : ℂ, mo303976_embedding 0 z = X) ∧
    (∃ w : ℂ, mo303976_embedding 1 w = X) at hX
  rcases hX with ⟨⟨z, hz⟩, ⟨w, hw⟩⟩
  have hzw := hz.trans hw.symm
  have h00 := congrArg (fun B : M 2 ℝ => B 0 0) hzw
  have h11 := congrArg (fun B : M 2 ℝ => B 1 1) hzw
  have h10 := congrArg (fun B : M 2 ℝ => B 1 0) hzw
  change z.re - 0 * z.im = w.re - 1 * w.im at h00
  change z.re + 0 * z.im = w.re + 1 * w.im at h11
  change z.im = w.im at h10
  have him : z.im = 0 := by linarith only [h00, h11, h10]
  have hscalar : mo303976_complexMatrix 0 z = !![z.re, 0; 0, z.re] := by
    simp [mo303976_complexMatrix, him]
  rw [← hz]
  change mo303976_reflectionMatrix * mo303976_complexMatrix 0 z =
    mo303976_complexMatrix 0 z * mo303976_reflectionMatrix
  simp [hscalar, mo303976_reflectionMatrix, mul_neg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by
  intro h
  have hle :
      aut (Set.range (mo303976_embedding 0)) ⊔ aut (Set.range (mo303976_embedding 1)) ≤
        mo303976_positiveDet :=
    sup_le (mo303976_aut_le_positiveDet 0) (mo303976_aut_le_positiveDet 1)
  rw [h 2 ℝ ℂ ℂ (mo303976_embedding 0) (mo303976_embedding 1)] at hle
  have hpos := hle mo303976_reflection_mem
  change 0 < Matrix.det (!![-1, 0; 0, 1] : M 2 ℝ) at hpos
  norm_num [Matrix.det_fin_two_of] at hpos
