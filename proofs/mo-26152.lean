import OMAStatements.S_mo_26152

open OMA.S_mo_26152
open scoped BigOperators Matrix
open Matrix

lemma mo_ordered_det {m d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin d) ℝ) :
    (∑ f : Fin d → Fin m, (L.submatrix id f).det * (R.submatrix f id).det) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * (L * R).det := by
  classical
  have hexpand (M : Matrix (Fin d) (Fin d) ℝ) :
      M.det = ∑ σ : Equiv.Perm (Fin d), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose M, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hmul : (L * R).det =
      ∑ f : Fin d → Fin m, (∏ i, L i (f i)) * (R.submatrix f id).det := by
    rw [hexpand]
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    rw [hexpand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  rw [hmul]
  simp only [hexpand (L.submatrix id _), Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin d),
        ∑ f : Fin d → Fin m, (∏ i, L i (f i)) * (R.submatrix f id).det := by
      apply Finset.sum_congr rfl
      intro σ hσ
      let e : (Fin d → Fin m) ≃ (Fin d → Fin m) :=
        { toFun := fun f => f ∘ σ
          invFun := fun f => f ∘ σ.symm
          left_inv := fun f => by funext i; simp
          right_inv := fun f => by funext i; simp }
      apply Fintype.sum_equiv e
      intro f
      have hd : (R.submatrix (e f) id).det =
          (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * (R.submatrix f id).det :=
        Matrix.det_permute σ (R.submatrix f id)
      rw [hd]
      change _ * (R.submatrix f id).det =
        (∏ i, L i (f (σ i))) *
          ((↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * (R.submatrix f id).det)
      simp only [Matrix.submatrix_apply, id_eq]
      ring
    _ = _ := by simp

lemma mo_det_cramer {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (j : Fin d) (h : B.det ≠ 0) :
    (B.updateCol j v).det = B.det * (B⁻¹ *ᵥ v) j := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr h
  have hc : B *ᵥ B.cramer v = B.det • v := Matrix.mulVec_cramer B v
  have he := congrArg (fun w => B⁻¹ *ᵥ w) hc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hu, Matrix.one_mulVec,
    Matrix.mulVec_smul] at he
  simpa only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] using congrFun he j

lemma mo_volume (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (h : (Aᵀ * A).det ≠ 0) (j : Fin d) :
    ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
      (∑ f : Fin d → Fin m, (A.submatrix f id).det^2 *
          ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) /
        (∑ f : Fin d → Fin m, (A.submatrix f id).det^2) := by
  classical
  let c : ℝ := Fintype.card (Equiv.Perm (Fin d))
  have hc : c ≠ 0 := by
    change (↑(Fintype.card (Equiv.Perm (Fin d))) : ℝ) ≠ 0
    exact_mod_cast Fintype.card_ne_zero
  have ht (f : Fin d → Fin m) :
      (Aᵀ.submatrix id f).det = (A.submatrix f id).det :=
    Matrix.det_transpose (A.submatrix f id)
  have hden : (∑ f : Fin d → Fin m, (A.submatrix f id).det^2) =
      c * (Aᵀ * A).det := by
    simpa only [ht, pow_two] using mo_ordered_det Aᵀ A
  have hu : Aᵀ * (A.updateCol j y) = (Aᵀ * A).updateCol j (Aᵀ *ᵥ y) := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, hk]
  have hs (f : Fin d → Fin m) :
      (A.updateCol j y).submatrix f id = (A.submatrix f id).updateCol j (y ∘ f) := by
    ext i k
    simp [Matrix.updateCol_apply, Function.comp_apply]
  have hn : (∑ f : Fin d → Fin m, (A.submatrix f id).det^2 *
      ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) =
      c * ((Aᵀ * A).updateCol j (Aᵀ *ᵥ y)).det := by
    rw [← hu, ← mo_ordered_det]
    apply Finset.sum_congr rfl
    intro f hf
    rw [ht, hs]
    by_cases hz : (A.submatrix f id).det = 0
    · simp [hz]
    · rw [mo_det_cramer _ _ _ hz]
      ring
  rw [hden, hn, mo_det_cramer _ _ _ h]
  field_simp [hc, h]

lemma mo_loss_add {m : ℕ} (u y v : Fin m → ℝ)
    (h : (∑ i, (u i - y i) * v i) = 0) :
    loss (fun i => u i + v i) y = loss u y + dot v v := by
  unfold loss dot
  calc
    _ = ∑ i, ((u i - y i)^2 + v i * v i + 2 * ((u i - y i) * v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]
      ring

lemma mo_dot_comm {m : ℕ} (a b : Fin m → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

lemma mo_wedge_sum {m : ℕ} (a b u v : Fin m → ℝ) :
    (∑ i, ∑ j, wedge a b i j * wedge u v i j) =
      2 * (dot a u * dot b v - dot a v * dot b u) := by
  calc
    _ = ∑ i, ∑ j, ((a i * u i) * (b j * v j) + (b i * v i) * (a j * u j) -
        (a i * v i) * (b j * u j) - (b i * u i) * (a j * v j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold wedge
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, dot]
      ring

lemma mo_average_mass {m : ℕ} (a b u v : Fin m → ℝ) (h : mass a b ≠ 0) :
    mass a b * average a b u v = 2 * (dot a u * dot b v - dot a v * dot b u) := by
  unfold average
  rw [mul_comm (mass a b), div_mul_cancel₀ _ h, ← mo_wedge_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : wedge a b i j = 0
  · simp [hz]
  · field_simp [hz]

lemma mo_two_variables (m : ℕ) (a b y : Fin m → ℝ) (hm : 0 < mass a b) :
    let x := average a b y b
    let z := average a b a y
    ∀ s t : ℝ, loss (fun i => a i*x+b i*z) y ≤ loss (fun i => a i*s+b i*t) y := by
  intro x z s t
  have hd : mass a b = 2 * (dot a a * dot b b - dot a b ^ 2) := by
    simpa only [mass, pow_two, mo_dot_comm b a] using mo_wedge_sum a b a b
  have hx : mass a b * x = 2 * (dot a y * dot b b - dot a b * dot b y) := by
    exact mo_average_mass a b y b hm.ne'
  have hz : mass a b * z = 2 * (dot a a * dot b y - dot a y * dot a b) := by
    simpa only [mo_dot_comm b a] using mo_average_mass a b a y hm.ne'
  have ha : dot a a * x + dot a b * z = dot a y := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination dot a a * hx + dot a b * hz - dot a y * hd
  have hb : dot a b * x + dot b b * z = dot b y := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination dot a b * hx + dot b b * hz - dot b y * hd
  let u : Fin m → ℝ := fun i => a i * x + b i * z
  let v : Fin m → ℝ := fun i => a i * (s-x) + b i * (t-z)
  have hr (w : Fin m → ℝ) : (∑ i, (u i - y i) * w i) =
      dot a w * x + dot b w * z - dot y w := by
    calc
      _ = ∑ i, ((a i * w i) * x + (b i * w i) * z - y i * w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [u]
        ring
      _ = _ := by simp only [dot, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul]
  have hra : (∑ i, (u i - y i) * a i) = 0 := by
    rw [hr, mo_dot_comm b a, mo_dot_comm y a, ha, sub_self]
  have hrb : (∑ i, (u i - y i) * b i) = 0 := by
    rw [hr, mo_dot_comm y b, hb, sub_self]
  have hv : (∑ i, (u i - y i) * v i) = 0 := by
    simp only [v, mul_add, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, hra, hrb, zero_mul, add_zero]
  have hp : (fun i => a i*s+b i*t) = fun i => u i + v i := by
    funext i
    dsimp [u, v]
    ring
  change loss u y ≤ loss (fun i => a i*s+b i*t) y
  rw [hp, mo_loss_add u y v hv]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

lemma mo_certificate (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ)
    (hn : ∀ j, (∑ i, (prediction A x i - y i) * A i j) = 0)
    (h : Fin d → ℝ) :
    loss (prediction A (x+h)) y = loss (prediction A x) y +
      dot (prediction A h) (prediction A h) ∧
    ∀ k E : ℝ, 0 < k → k * dot h h ≤ dot (prediction A h) (prediction A h) →
      loss (prediction A (x+h)) y ≤ E → dot h h ≤ (E - loss (prediction A x) y) / k := by
  have hc : (∑ i, (prediction A x i - y i) * prediction A h i) = 0 := by
    change (∑ i, (prediction A x i - y i) * ∑ j, A i j * h j) = 0
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hn, zero_mul, Finset.sum_const_zero]
  have hp : prediction A (x+h) = fun i => prediction A x i + prediction A h i := by
    funext i
    simp only [prediction, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have he : loss (prediction A (x+h)) y = loss (prediction A x) y +
      dot (prediction A h) (prediction A h) := by
    rw [hp]
    exact mo_loss_add _ _ _ hc
  refine ⟨he, ?_⟩
  intro k E hk hlow hE
  apply (le_div_iff₀ hk).2
  rw [mul_comm]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  exact ⟨mo_two_variables, mo_volume, mo_certificate⟩
