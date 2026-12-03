import OMAStatements.S_arxiv_2210_14883

open OMA.S_arxiv_2210_14883

private lemma e12_one {K : Type*} [Field K] {n : ℕ} :
    e12 (1 : Mat2 K n) = 1 := by
  ext i j
  simp only [e12, Matrix.of_apply, Matrix.one_apply]
  rcases i with ⟨i1, i2, i3⟩; rcases j with ⟨j1, j2, j3⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

private lemma e23_one {K : Type*} [Field K] {n : ℕ} :
    e23 (1 : Mat2 K n) = 1 := by
  ext i j
  simp only [e23, Matrix.of_apply, Matrix.one_apply]
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

private lemma e12_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) :
    e12 (a * b) = e12 a * e12 b := by
  ext i j
  simp only [e12, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  by_cases hij : i.2.2 = j.2.2
  · rw [hij, Finset.sum_eq_single j.2.2]
    · simp
    · intro k3 _ hk3
      simp [hk3.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  · simp only [if_neg hij, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k3 _ => ?_
    by_cases hik : i.2.2 = k3
    · have hkj : k3 ≠ j.2.2 := fun h => hij (hik.trans h)
      simp [hik, hkj]
    · simp [hik]

private lemma e23_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) :
    e23 (a * b) = e23 a * e23 b := by
  ext i j
  simp only [e23, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [↓reduceIte, one_mul]
    by_cases hij : i.1 = j.1
    · simp [hij, Finset.mul_sum]
    · simp [hij]
  · intro k _ hk
    refine Finset.sum_eq_zero fun k2 _ => ?_
    simp [hk.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

private lemma e12_mul_inv {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e12 (u : Mat2 K n) * e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [← e12_mul, Units.mul_inv, e12_one]

private lemma e12_inv_mul {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (u : Mat2 K n) = 1 := by
  rw [← e12_mul, Units.inv_mul, e12_one]

private lemma e23_mul_inv {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e23 (u : Mat2 K n) * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [← e23_mul, Units.mul_inv, e23_one]

private lemma e23_inv_mul {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (u : Mat2 K n) = 1 := by
  rw [← e23_mul, Units.inv_mul, e23_one]

private lemma lemma_4_1_a {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
      e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
  simp only [ybc, sub_mul, mul_sub, mul_assoc]
  rw [e23_mul_inv, mul_one]
  have h : e12 (u : Mat2 K n) * (e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
      (e23 (v : Mat2 K n) * e12 (w : Mat2 K n))) =
      e23 (v : Mat2 K n) * e12 (w : Mat2 K n) := by
    rw [← mul_assoc (e12 (u : Mat2 K n)), e12_mul_inv, one_mul]
  rw [h]
  abel

private lemma lemma_4_1_b {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
      e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  simp only [ybc, sub_mul, mul_sub, mul_assoc]
  rw [e12_mul_inv, mul_one]
  have h : e23 (v : Mat2 K n) * (e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
      (e12 (u : Mat2 K n) * e23 (w : Mat2 K n))) =
      e12 (u : Mat2 K n) * e23 (w : Mat2 K n) := by
    rw [← mul_assoc (e23 (v : Mat2 K n)), e23_mul_inv, one_mul]
  rw [h]
  abel

private lemma cor_4_2_1 {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v = 0 ↔ ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  have h := lemma_4_1_b u v w
  constructor
  · intro hu
    rw [hu, zero_mul, zero_add] at h
    have h2 := congr_arg (e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * ·) h
    rw [← mul_assoc, e23_inv_mul, one_mul, mul_zero] at h2
    exact h2
  · intro hw
    rw [hw, mul_zero, add_zero] at h
    have h2 := congr_arg (· * e12 (v : Mat2 K n)) h
    rw [mul_assoc, e12_inv_mul, mul_one, zero_mul] at h2
    exact h2

private lemma cor_4_2_2 {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v = 0 ↔ ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
  have h := lemma_4_1_a u v w
  constructor
  · intro hu
    rw [hu, zero_mul, zero_add] at h
    have h2 := congr_arg (e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * ·) h
    rw [← mul_assoc, e12_inv_mul, one_mul, mul_zero] at h2
    exact h2
  · intro hu'
    rw [hu', mul_zero, add_zero] at h
    have h2 := congr_arg (· * e23 (u : Mat2 K n)) h
    rw [mul_assoc, e23_inv_mul, mul_one, zero_mul] at h2
    exact h2

private lemma cor_4_2_3_dir {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ)
    (h : ybc (u : Mat2 K n) w v = 0) :
    ybc ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)
      ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  have hEq : e12 (u : Mat2 K n) * e23 (w : Mat2 K n) * e12 (v : Mat2 K n) =
      e23 (v : Mat2 K n) * e12 (w : Mat2 K n) * e23 (u : Mat2 K n) := sub_eq_zero.mp h
  have hR : (e23 (v : Mat2 K n) * e12 (w : Mat2 K n) * e23 (u : Mat2 K n)) *
      (e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
        e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) = 1 := by
    calc _ = e23 (v : Mat2 K n) * (e12 (w : Mat2 K n) * ((e23 (u : Mat2 K n) *
        e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) * (e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
        e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)))) := by simp only [mul_assoc]
      _ = e23 (v : Mat2 K n) * ((e12 (w : Mat2 K n) * e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) *
        e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) := by rw [e23_mul_inv, one_mul]; simp only [mul_assoc]
      _ = e23 (v : Mat2 K n) * e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) := by
        rw [e12_mul_inv, one_mul]
      _ = 1 := e23_mul_inv v
  have hL : (e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
      e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) *
      (e12 (u : Mat2 K n) * e23 (w : Mat2 K n) * e12 (v : Mat2 K n)) = 1 := by
    calc _ = e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
        ((e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (u : Mat2 K n)) *
        (e23 (w : Mat2 K n) * e12 (v : Mat2 K n)))) := by simp only [mul_assoc]
      _ = e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * ((e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
        e23 (w : Mat2 K n)) * e12 (v : Mat2 K n)) := by
        rw [e12_inv_mul, one_mul]; simp only [mul_assoc]
      _ = e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (v : Mat2 K n) := by
        rw [e23_inv_mul, one_mul]
      _ = 1 := e12_inv_mul v
  rw [ybc, sub_eq_zero]
  calc e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
        e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)
      = (e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
          e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) *
          ((e23 (v : Mat2 K n) * e12 (w : Mat2 K n) * e23 (u : Mat2 K n)) *
          (e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
            e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n))) := by rw [hR, mul_one]
    _ = ((e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
          e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) *
          (e12 (u : Mat2 K n) * e23 (w : Mat2 K n) * e12 (v : Mat2 K n))) *
          (e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
            e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)) := by rw [← hEq]; simp only [mul_assoc]
    _ = e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) *
          e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) := by rw [hL, one_mul]

private lemma cor_4_2_3 {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v = 0 ↔
      ybc ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) ((w⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)
        ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  constructor
  · exact cor_4_2_3_dir u v w
  · intro h
    have h2 := cor_4_2_3_dir v⁻¹ u⁻¹ w⁻¹ h
    simpa only [inv_inv] using h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  refine ⟨⟨lemma_4_1_a u v w, lemma_4_1_b u v w⟩, cor_4_2_1 u v w, cor_4_2_2 u v w,
    cor_4_2_3 u v w, ?_, ?_, ?_⟩
  · rw [cor_4_2_1 u v w, cor_4_2_3 w v⁻¹ u]
    simp only [inv_inv]
  · rw [cor_4_2_2 u v w, cor_4_2_3 u⁻¹ w v]
    simp only [inv_inv]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ybc, e12_one, e23_one]
    · simp [ybc, e12_one, e23_one]
    · rw [ybc, e12_one, e23_one, mul_one, mul_one, e12_mul_inv, e23_inv_mul, sub_self]
    · rw [ybc, e12_one, e23_one, mul_one, mul_one, e12_inv_mul, e23_mul_inv, sub_self]
