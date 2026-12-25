import OMAStatements.S_mo_83672

open OMA.S_mo_83672
open Polynomial

namespace OMA.P83672

section ring

variable {A : Type} [CommRing A]

theorem uniq {r : ℕ} {H lam : A} {P Q : A[X]} (hP : IsObstructionChern r H lam P)
    (hQ : IsObstructionChern r H lam Q) : P = Q := by
  have h : P * (X - C lam) = Q * (X - C lam) := by
    unfold IsObstructionChern at hP hQ
    rw [hP, hQ]
  exact (monic_X_sub_C lam).isRegular.right h

/-- The explicit solution. -/
noncomputable def sol (r : ℕ) (H lam : A) : A[X] :=
  ∑ k ∈ Finset.range (r + 1), (X - C lam) ^ k * C H ^ (r - k) * (((r + 1).choose (k + 1) : ℕ) : A[X])

theorem sol_spec (r : ℕ) (H lam : A) (hH : H ^ (r + 1) = 0) : IsObstructionChern r H lam (sol r H lam) := by
  unfold IsObstructionChern
  have e : (X + C (H - lam) : A[X]) = (X - C lam) + C H := by rw [C_sub]; ring
  have h0 : (C H : A[X]) ^ (r + 1) = 0 := by rw [← C_pow, hH, C_0]
  rw [e, add_pow, Finset.sum_range_succ', sol, Finset.sum_mul]
  have z : (X - C lam : A[X]) ^ 0 * C H ^ (r + 1 - 0) * (((r + 1).choose 0 : ℕ) : A[X]) = 0 := by
    rw [Nat.sub_zero, h0]
    ring
  rw [z, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_add_right, pow_succ]
  ring

theorem sol_eval (r : ℕ) (H lam : A) (hr : 1 ≤ r) (hl : lam ^ 2 = 0) : (sol r H lam).eval 0 =
    ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  unfold sol
  rw [Finset.sum_range_succ', Finset.sum_range_succ', eval_add, eval_add, eval_finset_sum]
  have z : ∑ k ∈ Finset.range s, eval 0 ((X - C lam : A[X]) ^ (k + 1 + 1) * C H ^ (s + 1 - (k + 1 + 1))
      * (((s + 1 + 1).choose (k + 1 + 1 + 1) : ℕ) : A[X])) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_natCast]
    have : (0 - lam) ^ (k + 1 + 1) = 0 := by
      have e : (0 - lam) ^ (k + 1 + 1) = (0 - lam) ^ k * lam ^ 2 := by ring
      rw [e, hl, mul_zero]
    rw [this, zero_mul, zero_mul]
  rw [z]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_natCast]
  have c1 : (s + 1 + 1).choose (0 + 1) = s + 1 + 1 := by rw [zero_add, Nat.choose_one_right]
  have c2 : (s + 1 + 1).choose (0 + 1 + 1) = (s + 1 + 1).choose 2 := rfl
  have e1 : s + 1 - (0 + 1) = s := by omega
  have e3 : s + 1 - 0 = s + 1 := by omega
  rw [c1, c2, e1, e3]
  ring

theorem part1 (r : ℕ) (H lam : A) (hr : 1 ≤ r) (hH : H ^ (r + 1) = 0) (hl : lam ^ 2 = 0) :
      (∃! P : A[X], IsObstructionChern r H lam P) ∧
      ∀ P : A[X], IsObstructionChern r H lam P →
        P.Monic ∧ (Nontrivial A → P.natDegree = r) ∧
        P.eval 0 = ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam) := by
  refine ⟨⟨sol r H lam, sol_spec r H lam hH, fun Q hQ => uniq hQ (sol_spec r H lam hH)⟩, fun P hP => ?_⟩
  have hm : (X - C lam : A[X]).Monic := monic_X_sub_C lam
  have hpow : ((X + C (H - lam) : A[X]) ^ (r + 1)).Monic := (monic_X_add_C _).pow _
  have hPm : P.Monic := by
    have h : (P * (X - C lam)).Monic := by
      unfold IsObstructionChern at hP
      rw [hP]
      exact hpow
    exact Monic.of_mul_monic_right hm h
  refine ⟨hPm, fun hA => ?_, ?_⟩
  · have h := congrArg natDegree hP
    rw [hPm.natDegree_mul hm, (monic_X_add_C _).natDegree_pow, natDegree_X_sub_C, natDegree_X_add_C] at h
    omega
  · rw [uniq hP (sol_spec r H lam hH)]
    exact sol_eval r H lam hr hl

end ring

theorem part2 {A : Type} [CommRing A] [Algebra ℚ A] (r : ℕ) (H lam : A) (I : A →ₗ[ℚ] ℚ) (P : A[X])
    (hr : 1 ≤ r) (hH : H ^ (r + 1) = 0) (hl : lam ^ 2 = 0) (hI : I (H ^ r * lam) = 1 / 24)
    (hP : IsObstructionChern r H lam P) : I (H * P.eval 0) = -(r * (r + 1) : ℚ) / 48 := by
  have h1 := ((part1 r H lam hr hH hl).2 P hP).2.2
  have h2 : H * H ^ (r - 1) = H ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have h3 : H * H ^ r = 0 := by rw [← pow_succ', hH]
  have e : H * P.eval 0 = -((((r + 1).choose 2 : ℕ) : ℚ) • (H ^ r * lam)) := by
    rw [h1, Algebra.smul_def, map_natCast]
    linear_combination ((r + 1 : ℕ) : A) * h3 - (((r + 1).choose 2 : ℕ) : A) * lam * h2
  rw [e, map_neg, map_smul, hI, Nat.cast_choose_two, smul_eq_mul]
  push_cast
  ring

theorem model (r : ℕ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (H lam : A) (I : A →ₗ[ℚ] ℚ),
      H ^ (r + 1) = 0 ∧ lam ^ 2 = 0 ∧ I (H ^ r * lam) = 1 / 24 := by
  let B : Type := AdjoinRoot (X ^ (r + 1) : ℚ[X])
  let x : B := AdjoinRoot.root (X ^ (r + 1) : ℚ[X])
  have hx : ∀ k : ℕ, x ^ k = AdjoinRoot.mk (X ^ (r + 1) : ℚ[X]) (X ^ k) := by
    intro k
    rw [map_pow, AdjoinRoot.mk_X]
  have x0 : x ^ (r + 1) = 0 := by rw [hx, AdjoinRoot.mk_self]
  have x1 : x ^ r ≠ 0 := by
    rw [hx, Ne, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff]
    intro h
    have := h r (Nat.lt_succ_self r)
    rw [coeff_X_pow_self] at this
    exact one_ne_zero this
  let H : TrivSqZeroExt B B := TrivSqZeroExt.inl x
  let lam : TrivSqZeroExt B B := TrivSqZeroExt.inr 1
  have hv : H ^ r * lam ≠ 0 := by
    intro h
    have h1 := congrArg TrivSqZeroExt.snd h
    have h2 : TrivSqZeroExt.snd (H ^ r * lam) = x ^ r := by
      change TrivSqZeroExt.snd ((TrivSqZeroExt.inl x : TrivSqZeroExt B B) ^ r * TrivSqZeroExt.inr 1) = x ^ r
      rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one]
    rw [h2] at h1
    exact x1 h1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (TrivSqZeroExt B B), φ (H ^ r * lam) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 hcon)
  refine ⟨TrivSqZeroExt B B, inferInstance, inferInstance, H, lam, (1 / 24 / φ (H ^ r * lam)) • φ, ?_, ?_, ?_⟩
  · change (TrivSqZeroExt.inl x : TrivSqZeroExt B B) ^ (r + 1) = 0
    rw [TrivSqZeroExt.inl_pow, x0, TrivSqZeroExt.inl_zero]
  · change (TrivSqZeroExt.inr 1 : TrivSqZeroExt B B) ^ 2 = 0
    rw [pow_two, TrivSqZeroExt.inr_mul_inr]
  · rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hφ]

theorem dims (r k : ℕ) (e : Fin k → ℕ) : dimGhost r k e = virtualDim r 1 (∑ i, e i) + (r - k) := by
  unfold dimGhost virtualDim dimRational
  have : ∑ i, (((r : ℤ) + 1) * (e i : ℤ) + r - 3 + 1) = (r + 1) * ∑ i, (e i : ℤ) + k * (r - 2) := by
    rw [Finset.mul_sum]
    have h : ∀ i, ((r : ℤ) + 1) * (e i : ℤ) + r - 3 + 1 = (r + 1) * (e i : ℤ) + (r - 2) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [this]
  push_cast
  ring

theorem obstruction_eq {A : Type} [CommRing A] (H lam psi : A) (P : A[X]) (hH : H ^ 4 = 0) (hl : lam ^ 2 = 0)
    (hP : IsObstructionChern 3 H lam P) :
    obstruction P lam psi = 6 * H ^ 2 + 4 * H * psi + psi ^ 2 - lam * (4 * H + psi) := by
  have hl' : (C lam : A[X]) ^ 2 = 0 := by rw [← C_pow, hl, C_0]
  have hH' : (C H : A[X]) ^ 4 = 0 := by rw [← C_pow, hH, C_0]
  have e : P = X ^ 3 + (4 * C H - 3 * C lam) * X ^ 2 + (6 * C H ^ 2 - 8 * C H * C lam) * X
      + (4 * C H ^ 3 - 6 * C H ^ 2 * C lam) := by
    apply uniq hP
    unfold IsObstructionChern
    rw [C_sub]
    linear_combination (4 * C H * C lam - 4 * C H * X - C lam ^ 2 + 4 * C lam * X - 3 * X ^ 2) * hl' - hH'
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  let n : A := lam + psi
  let q : A[X] := X ^ 2 + C (4 * H - 3 * lam + n) * X + C (6 * H ^ 2 - 8 * H * lam + n * (4 * H - 3 * lam) + n ^ 2)
  let ρ : A := 4 * H ^ 3 - 6 * H ^ 2 * lam + n * (6 * H ^ 2 - 8 * H * lam + n * (4 * H - 3 * lam) + n ^ 2)
  have hdiv : P /ₘ (X - C (lam + psi)) = q := by
    refine (div_modByMonic_unique q (C ρ) (monic_X_sub_C (lam + psi)) ⟨?_, ?_⟩).1
    · rw [e]
      simp only [q, ρ, n, C_add, C_sub, C_mul, C_pow, map_ofNat]
      ring
    · rw [degree_X_sub_C]
      exact lt_of_le_of_lt degree_C_le zero_lt_one
  unfold obstruction
  rw [hdiv]
  simp only [q, n, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination (-2) * hl

theorem part4 {A : Type} [CommRing A] [Algebra ℚ A] (H lam psi : A) (P : A[X])
    (hH : H ^ 4 = 0) (hl : lam ^ 2 = 0) (hP : IsObstructionChern 3 H lam P) :
        obstruction P lam psi = 6 * H ^ 2 + 4 * H * psi + psi ^ 2 - lam * (4 * H + psi) ∧
        ∀ (I : A →ₗ[ℚ] ℚ) (gam : A) (d N : ℚ),
          I (H ^ 2 * gam) = 0 → I (H * psi * gam) = 0 → I (psi ^ 2 * gam) = 0 →
          I (lam * H * gam) = d * N / 24 → I (lam * psi * gam) = -2 * N / 24 →
            I (obstruction P lam psi * gam) = -(2 * d - 1) * N / 12 := by
  have ho := obstruction_eq H lam psi P hH hl hP
  refine ⟨ho, fun I gam d N h1 h2 h3 h4 h5 => ?_⟩
  have e : obstruction P lam psi * gam = (6 : ℚ) • (H ^ 2 * gam) + (4 : ℚ) • (H * psi * gam) + psi ^ 2 * gam
      - (4 : ℚ) • (lam * H * gam) - lam * psi * gam := by
    rw [ho]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [e]
  simp only [map_add, map_sub, map_smul, h1, h2, h3, h4, h5, smul_eq_mul]
  ring

end OMA.P83672

open OMA.P83672 in
theorem OMA.solution : type_of% @OMA.S_mo_83672.main := by
  refine ⟨fun A _ r H lam hr hH hl => part1 r H lam hr hH hl,
    fun A _ _ r H lam I P hr hH hl hI hP => part2 r H lam I P hr hH hl hI hP, model, dims,
    fun A _ _ H lam psi P hH hl hP => part4 H lam psi P hH hl hP⟩
