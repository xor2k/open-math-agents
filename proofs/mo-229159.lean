import OMAStatements.S_mo_229159

open Matrix OMA.S_mo_229159

theorem OMA.solution : type_of% @OMA.S_mo_229159.main := by
  have dvd2 : ∀ a : ℤ, (2 : ℤ) ∣ a ↔ (a : ZMod 2) = 0 := fun a =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).symm
  have sq2 : ∀ a : ZMod 2, a * a = a := by decide
  have quad : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ x : Fin n → ZMod 2,
      x ⬝ᵥ A *ᵥ x = x ⬝ᵥ (fun i => A i i) := by
    intro n A hA x
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    have : ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, x i * (A i j * x j) = ∑ i ∈ s, x i * A i i := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
        rw [ih]
        have e : ∑ i ∈ s, x i * (A i a * x a) = ∑ j ∈ s, x a * (A a j * x j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hA.apply a i]
          ring
        rw [e]
        have e2 : x a * (A a a * x a) = x a * A a a := by
          rw [mul_left_comm, sq2, mul_comm]
        rw [e2]
        linear_combination h2 (∑ j ∈ s, x a * (A a j * x j))
    simpa [dotProduct, mulVec, Finset.mul_sum] using this Finset.univ
  have gen : ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℤ), Q.IsSymm → IsUnit Q.det →
      (∃ v, IsWu Q v) ∧
      (∀ v v', IsWu Q v → IsWu Q v' → ∀ i, (2 : ℤ) ∣ v i - v' i) ∧
      (∀ v, IsWu Q v → ((∀ i, (2 : ℤ) ∣ v i) ↔ ∀ x : Fin n → ℤ, (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ x)) ∧
      (∀ (P : Matrix (Fin n) (Fin n) ℤ) v, IsWu Q (P *ᵥ v) → IsUnit P.det → IsWu (Pᵀ * Q * P) v) := by
    intro n Q hQ hd
    let f := Int.castRingHom (ZMod 2)
    let A := Q.map f
    have hA : A.IsSymm := hQ.map f
    have hAd : IsUnit A.det := by
      have : A.det = f Q.det := (f.map_det Q).symm
      rw [this]
      exact hd.map f
    have cast1 : ∀ x y : Fin n → ℤ, ((x ⬝ᵥ Q *ᵥ y : ℤ) : ZMod 2) =
        (f ∘ x) ⬝ᵥ A *ᵥ (f ∘ y) := by
      intro x y
      change f (x ⬝ᵥ Q *ᵥ y) = _
      rw [f.map_dotProduct]
      congr 1
      funext i
      exact f.map_mulVec Q y i
    have lift : ∀ z : Fin n → ZMod 2, ∃ x : Fin n → ℤ, f ∘ x = z := by
      intro z
      choose x hx using fun i => ZMod.intCast_surjective (z i)
      exact ⟨x, funext hx⟩
    have wu : ∀ v, IsWu Q v ↔ A *ᵥ (f ∘ v) = fun i => A i i := by
      intro v
      constructor
      · intro h
        funext i
        obtain ⟨x, hx⟩ := lift (Pi.single i 1)
        have := (dvd2 _).1 (h x)
        rw [Int.cast_sub, cast1, cast1, hx, quad n A hA, sub_eq_zero] at this
        simpa using this.symm
      · intro h x
        rw [dvd2, Int.cast_sub, cast1, cast1, h, quad n A hA, sub_self]
    have inj : ∀ a b : Fin n → ZMod 2, A *ᵥ a = A *ᵥ b → a = b := by
      intro a b h
      have := congrArg (A⁻¹ *ᵥ ·) h
      simpa [mulVec_mulVec, nonsing_inv_mul A hAd] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := lift (A⁻¹ *ᵥ fun i => A i i)
      refine ⟨v, (wu v).2 ?_⟩
      rw [hv, mulVec_mulVec, mul_nonsing_inv A hAd, one_mulVec]
    · intro v v' hv hv' i
      have := congrFun (inj _ _ (((wu v).1 hv).trans ((wu v').1 hv').symm)) i
      rw [dvd2, Int.cast_sub, sub_eq_zero]
      exact this
    · intro v hv
      constructor
      · intro h x
        have h0 : f ∘ v = 0 := funext fun i => (dvd2 _).1 (h i)
        have := hv x
        have z : ((x ⬝ᵥ Q *ᵥ v : ℤ) : ZMod 2) = 0 := by
          rw [cast1, h0, mulVec_zero, dotProduct_zero]
        have := dvd_add this ((dvd2 _).2 z)
        simpa using this
      · intro h i
        have h0 : IsWu Q 0 := fun x => by simpa using h x
        have e := inj _ _ (((wu v).1 hv).trans ((wu 0).1 h0).symm)
        have := congrFun e i
        rw [dvd2]
        simpa [f] using this
    · intro P v h hP x
      have e : ∀ y : Fin n → ℤ, x ⬝ᵥ (Pᵀ * Q * P) *ᵥ y = (P *ᵥ x) ⬝ᵥ Q *ᵥ (P *ᵥ y) := by
        intro y
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [e, e]
      exact h (P *ᵥ x)
  have hsym : E8.IsSymm := by
    unfold Matrix.IsSymm
    decide
  have hdet : E8.det = 1 := by
    let L : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0;
      1, 2, 0, 0, 0, 0, 0, 0;
      1, 2, 3, 0, 0, 0, 0, 0;
      1, 2, 3, 4, 0, 0, 0, 0;
      1, 2, 3, 4, 5, 0, 0, 0;
      1, 2, 3, 4, 5, 6, 0, 0;
      1, 2, 3, 4, 5, 6, 7, 0;
      3, 6, 9, 12, 15, 10, 5, 8]
    let U : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, 0, 0, 0, 0, 0, 0;
      0, 3, -2, 0, 0, 0, 0, 0;
      0, 0, 4, -3, 0, 0, 0, 0;
      0, 0, 0, 5, -4, 0, 0, 0;
      0, 0, 0, 0, 6, -5, 0, -5;
      0, 0, 0, 0, 0, 7, -6, -5;
      0, 0, 0, 0, 0, 0, 8, -5;
      0, 0, 0, 0, 0, 0, 0, 1]
    have hLU : L * E8 = U := by decide +kernel
    have hL : L.BlockTriangular OrderDual.toDual := by
      intro i j h
      change i < j at h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    have hU : U.BlockTriangular id := by
      intro i j h
      change j < i at h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    have h := congrArg Matrix.det hLU
    rw [det_mul, det_of_isLowerTriangular L hL, det_of_isUpperTriangular hU] at h
    have e1 : (∏ i, L i i) = 40320 := by decide +kernel
    have e2 : (∏ i, U i i) = 40320 := by decide +kernel
    rw [e1, e2] at h
    omega
  have expand : ∀ x : Fin 8 → ℤ, x ⬝ᵥ E8 *ᵥ x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - x 0 * x 1 - x 1 * x 2 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 4 * x 7) := by
    intro x
    simp [dotProduct, mulVec, Fin.sum_univ_succ, E8]
    ring
  have even : ∀ x : Fin 8 → ℤ, (2 : ℤ) ∣ x ⬝ᵥ E8 *ᵥ x := fun x => by
    rw [expand]
    exact dvd_mul_right _ _
  have pos : ∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E8 *ᵥ x := by
    intro x hx
    have sos : 840 * (x ⬝ᵥ E8 *ᵥ x) =
        420 * (2 * x 0 - x 1) ^ 2 + 140 * (3 * x 1 - 2 * x 2) ^ 2 + 70 * (4 * x 2 - 3 * x 3) ^ 2
        + 42 * (5 * x 3 - 4 * x 4) ^ 2 + 28 * (6 * x 4 - 5 * x 5 - 5 * x 7) ^ 2
        + 20 * (7 * x 5 - 6 * x 6 - 5 * x 7) ^ 2 + 15 * (8 * x 6 - 5 * x 7) ^ 2
        + 105 * x 7 ^ 2 := by
      rw [expand]
      ring
    by_contra hc
    apply hx
    have nn : ∀ (c a : ℤ), 0 < c → 0 ≤ c * a ^ 2 := fun c a hc => mul_nonneg hc.le (sq_nonneg a)
    have z : ∀ (c a : ℤ), 0 < c → c * a ^ 2 ≤ 0 → a = 0 := by
      intro c a hc h
      have : a ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hc
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg a))
    have n1 := nn 420 (2 * x 0 - x 1) (by norm_num)
    have n2 := nn 140 (3 * x 1 - 2 * x 2) (by norm_num)
    have n3 := nn 70 (4 * x 2 - 3 * x 3) (by norm_num)
    have n4 := nn 42 (5 * x 3 - 4 * x 4) (by norm_num)
    have n5 := nn 28 (6 * x 4 - 5 * x 5 - 5 * x 7) (by norm_num)
    have n6 := nn 20 (7 * x 5 - 6 * x 6 - 5 * x 7) (by norm_num)
    have n7 := nn 15 (8 * x 6 - 5 * x 7) (by norm_num)
    have n8 := nn 105 (x 7) (by norm_num)
    have z1 := z 420 (2 * x 0 - x 1) (by norm_num) (by linarith)
    have z2 := z 140 (3 * x 1 - 2 * x 2) (by norm_num) (by linarith)
    have z3 := z 70 (4 * x 2 - 3 * x 3) (by norm_num) (by linarith)
    have z4 := z 42 (5 * x 3 - 4 * x 4) (by norm_num) (by linarith)
    have z5 := z 28 (6 * x 4 - 5 * x 5 - 5 * x 7) (by norm_num) (by linarith)
    have z6 := z 20 (7 * x 5 - 6 * x 6 - 5 * x 7) (by norm_num) (by linarith)
    have z7 := z 15 (8 * x 6 - 5 * x 7) (by norm_num) (by linarith)
    have z8 := z 105 (x 7) (by norm_num) (by linarith)
    funext i
    have a7 : x 7 = 0 := z8
    have a6 : x 6 = 0 := by linarith
    have a5 : x 5 = 0 := by linarith
    have a4 : x 4 = 0 := by linarith
    have a3 : x 3 = 0 := by linarith
    have a2 : x 2 = 0 := by linarith
    have a1 : x 1 = 0 := by linarith
    have a0 : x 0 = 0 := by linarith
    fin_cases i
    exacts [a0, a1, a2, a3, a4, a5, a6, a7]
  refine ⟨gen, hsym, hdet, pos, even, fun x => by simpa using even x, by norm_num, ?_⟩
  intro P h
  have hdiag : ∀ i, (2 : ℤ) ∣ ∑ k, P k i := by
    intro i
    have e : (Pᵀ * P) i i = 2 := by
      rw [h]
      fin_cases i <;> rfl
    rw [mul_apply] at e
    simp only [transpose_apply] at e
    have : (2 : ℤ) ∣ ∑ k, (P k i * P k i - P k i) := by
      refine Finset.dvd_sum fun k _ => ?_
      have := Int.even_mul_pred_self (P k i)
      rw [mul_sub, mul_one] at this
      exact this.two_dvd
    rw [Finset.sum_sub_distrib, e] at this
    omega
  have hdP : IsUnit P.det := by
    have : P.det * P.det = 1 := by
      rw [← hdet, ← h, det_mul, det_transpose]
    exact IsUnit.of_mul_eq_one _ this
  obtain ⟨y, hy⟩ : ∃ y : Fin 8 → ℤ, ∀ i, ∑ k, P k i = 2 * y i := by
    choose y hy using hdiag
    exact ⟨y, hy⟩
  have e1 : (fun _ : Fin 8 => (1 : ℤ)) ᵥ* P = (2 : ℤ) • y := by
    funext i
    simpa [vecMul, dotProduct] using hy i
  have e2 := congrArg (fun w => w ᵥ* P⁻¹) e1
  simp only [vecMul_vecMul, mul_nonsing_inv P hdP, vecMul_one, smul_vecMul] at e2
  have e3 := congrFun e2 0
  simp only [Pi.smul_apply, smul_eq_mul] at e3
  omega
