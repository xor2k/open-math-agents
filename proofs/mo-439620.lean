import OMAStatements.S_mo_439620

open OMA.S_mo_439620
open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix

lemma qr_lift {n : ℕ} (Q R : Mat n) :
    lifted Q R = symmetricPart (Q * R) := by
  classical
  have h : exchange n * stack Q R = fromRows R Qᵀ := by
    ext i j
    cases i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, exchange, stack, Matrix.one_apply, ite_mul]
  rw [lifted, h, symmetricPart, Matrix.transpose_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, stack]

lemma qr_sym {n : ℕ} (A : Mat n) :
    (symmetricPart A)ᵀ = symmetricPart A := by
  simp [symmetricPart, add_comm]

lemma qr_fixed {n : ℕ} (A : Mat n) (h : Aᵀ = A) :
    symmetricPart A = A := by
  ext i j
  simp [symmetricPart, h]
  ring

lemma qr_rank_sym {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    (rankStep c v)ᵀ = rankStep c v := by
  ext i j
  simp [rankStep, vecMulVec, mul_comm]

lemma qr_step {n : ℕ} (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    ‖symmetricPart B - (symmetricPart A + rankStep c v)‖ ≤
      ‖B - (A + rankStep c v)‖ := by
  have h := qr_rank_sym c v
  have eq : symmetricPart B - (symmetricPart A + rankStep c v) =
      symmetricPart (B - (A + rankStep c v)) := by
    ext i j
    simp [symmetricPart, Matrix.transpose_sub, Matrix.transpose_add, h]
    ring
  rw [eq]
  generalize B - (A + rankStep c v) = E
  have ht : ‖Eᵀ‖ = ‖E‖ := frobenius_norm_transpose E
  rw [symmetricPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have he := norm_add_le E Eᵀ
  rw [ht] at he
  linarith

lemma qr_dot_transpose {n : ℕ} (E : Mat n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Eᵀ *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma qr_bilinear {n : ℕ} (E : Mat n) (κ : ℝ)
    (h : ∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤
      κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y))
    (x y : Fin n → ℝ) :
    |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hyx := h y x
  rw [mul_right_comm] at hyx
  have he : x ⬝ᵥ (symmetricPart E *ᵥ y) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (E *ᵥ y) + x ⬝ᵥ (Eᵀ *ᵥ y)) := by
    rw [symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add]
    rfl
  rw [he, qr_dot_transpose, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have ha := abs_add_le (x ⬝ᵥ (E *ᵥ y)) (y ⬝ᵥ (E *ᵥ x))
  linarith [h x y]

lemma qr_repair_sym {n : ℕ} (x r : Fin n → ℝ) :
    (repair x r)ᵀ = repair x r := by
  ext i j
  simp [repair, vecMulVec]
  ring

lemma qr_outer_mul {n : ℕ} (u v x : Fin n → ℝ) (i : Fin n) :
    (vecMulVec u v *ᵥ x) i = u i * (v ⬝ᵥ x) := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma qr_repair_mul {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    repair x r *ᵥ x = r := by
  funext i
  simp only [repair, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, qr_outer_mul]
  rw [dotProduct_comm r x]
  field_simp
  ring

lemma qr_inner_outer {n : ℕ} (u v : Fin n → ℝ) (B : Mat n) :
    innerF (vecMulVec u v) B = u ⬝ᵥ (B *ᵥ v) := by
  simp only [innerF, dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma qr_inner_smul {n : ℕ} (a : ℝ) (A B : Mat n) :
    innerF (a • A) B = a * innerF A B := by
  simp only [innerF, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma qr_inner_add {n : ℕ} (A B C : Mat n) :
    innerF (A + B) C = innerF A C + innerF B C := by
  simp only [innerF, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma qr_inner_sub {n : ℕ} (A B C : Mat n) :
    innerF (A - B) C = innerF A C - innerF B C := by
  simp only [innerF, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma qr_inner_comm {n : ℕ} (A B : Mat n) :
    innerF A B = innerF B A := by
  simp only [innerF, mul_comm]

lemma qr_inner_nonneg {n : ℕ} (A : Mat n) : 0 ≤ innerF A A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma qr_inner_repair {n : ℕ} (x r : Fin n → ℝ) (B : Mat n)
    (hs : Bᵀ = B) (hm : B *ᵥ x = r) :
    innerF (repair x r) B =
      2 * (r ⬝ᵥ r) / (x ⬝ᵥ x) - ((x ⬝ᵥ r) / (x ⬝ᵥ x)) ^ 2 := by
  have h : x ⬝ᵥ (B *ᵥ r) = r ⬝ᵥ (B *ᵥ x) := by
    rw [← qr_dot_transpose B r x, hs]
  simp only [repair, qr_inner_sub, qr_inner_smul, qr_inner_add, qr_inner_outer, h, hm]
  rw [div_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    rw [qr_lift]
    exact ⟨rfl, qr_sym _, qr_fixed _⟩
  · exact fun _ => qr_step
  · exact fun _ => qr_bilinear
  · intro n A Q R v c δ hA hQR t
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := qr_step (Q t * R t) (Q (t + 1) * R (t + 1)) (c t) (v t)
      rw [← qr_lift, ← qr_lift] at hs
      have he : lifted (Q (t + 1)) (R (t + 1)) - A (t + 1) =
          (lifted (Q (t + 1)) (R (t + 1)) -
            (lifted (Q t) (R t) + rankStep (c t) (v t))) +
            (lifted (Q t) (R t) - A t) := by
        rw [hA]
        abel
      rw [he, Finset.sum_range_succ]
      exact (norm_add_le _ _).trans (by linarith [hQR t])
  · intro n Q R x y hx
    dsimp only
    have hs : (lifted Q R)ᵀ = lifted Q R := by rw [qr_lift, qr_sym]
    have hm := qr_repair_mul x (y - lifted Q R *ᵥ x) hx
    refine ⟨?_, ?_, qr_inner_repair _ _ _ (qr_repair_sym _ _) hm⟩
    · rw [Matrix.transpose_add, hs, qr_repair_sym]
    · rw [Matrix.add_mulVec, hm]
      abel
  · intro n x r hx A hs hm
    let H := repair x r
    have he : innerF H A = innerF H H :=
      (qr_inner_repair x r A hs hm).trans
        (qr_inner_repair x r H (qr_repair_sym _ _) (qr_repair_mul _ _ hx)).symm
    have hn := qr_inner_nonneg (A - H)
    rw [qr_inner_sub, qr_inner_comm A (A - H), qr_inner_comm H (A - H),
      qr_inner_sub, qr_inner_sub, qr_inner_comm A H, he] at hn
    change innerF H H ≤ innerF A A
    linarith
