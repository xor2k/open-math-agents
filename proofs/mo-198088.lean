import OMAStatements.S_mo_198088

open OMA.S_mo_198088
open scoped BigOperators

private theorem invert_ghost {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) (i : ℕ) :
    (∑ j ∈ (Finset.range (i + 1)).filter (fun j => (j + 1) ∣ (i + 1)),
      (↑(j + 1) : A) * invert g j ^ ((i + 1) / (j + 1))) = g i := by
  rw [Finset.sum_filter, Finset.sum_range_succ, if_pos (dvd_refl _), Nat.div_self (by omega),
    pow_one]
  have hunit : (↑(i + 1) : A) * algebraMap ℚ A ((↑(i + 1) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [invert.eq_1 g i, ← mul_assoc, hunit, one_mul,
    Finset.sum_attach (Finset.range i) (fun j =>
      if (j + 1) ∣ (i + 1) then (↑(j + 1) : A) * invert g j ^ ((i + 1) / (j + 1)) else 0)]
  abel

private theorem map_invert {A B : Type*} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (g : ℕ → A) (i : ℕ) :
    f (invert g i) = invert (fun j => f (g j)) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [invert.eq_1 g i, invert.eq_1 (fun j => f (g j)) i]
    simp only [map_mul, AlgHom.commutes, map_sub, map_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j.val + 1) ∣ (i + 1)
    · simp [hj, ih j.val (Finset.mem_range.mp j.property)]
    · simp [hj]

private theorem image_eq (m i : ℕ) :
    MvPolynomial.aeval (fun k : Fin m => MvPolynomial.X k ^ (k.val + 1)) (w m i) =
      image m i := by
  unfold w image
  rw [map_invert]
  congr 1
  funext j
  simp only [map_sum, map_pow, MvPolynomial.aeval_X, ← pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  constructor
  · intro m i
    exact invert_ghost (fun j => ∑ k : Fin m, MvPolynomial.X k ^ (j + 1)) i
  · intro m n r
    let W : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k => w m k.val)
    let S : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k => MvPolynomial.X k ^ (k.val + 1))
    let I : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k => image m k.val)
    let T : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k => w m k.val ^ (k.val + 1))
    have hS : W.comp S = T := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [W, S, T]
    have hI (i : ℕ) : W (image m i) = T (w m i) := by
      rw [← image_eq]
      exact AlgHom.congr_fun hS (w m i)
    have hcomp : W.comp I = T.comp W := by
      apply MvPolynomial.algHom_ext
      intro k
      simpa [W, I, T] using hI k.val
    change W (formula m n r) = (T : Poly m → Poly m)^[r + 1] (w m n ^ (n + 1))
    induction r with
    | zero =>
      simp only [formula, Nat.zero_add, Function.iterate_one, map_pow, hI]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact AlgHom.congr_fun hcomp (formula m n r)
