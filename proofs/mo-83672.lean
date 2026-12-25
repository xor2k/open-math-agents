import OMAStatements.S_mo_83672
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_83672

noncomputable def Q {A : Type} [CommRing A] (r : ℕ) (H lam : A) : A[X] :=
  ∑ i ∈ Finset.range (r + 1), (X + C (H - lam)) ^ i * (C H) ^ (r + 1 - 1 - i)

lemma Q_spec {A : Type} [CommRing A] (r : ℕ) (H lam : A) (h : H ^ (r + 1) = 0) :
    IsObstructionChern r H lam (Q r H lam) := by
  unfold IsObstructionChern Q
  have h1 := (Commute.all (X + C (H - lam)) (C H)).geom_sum₂_mul (r + 1)
  have h2 : X + C (H - lam) - C H = X - C lam := by rw [C_sub]; ring
  rw [h2] at h1
  rw [h1, ← C_pow, h, C_0, sub_zero]

lemma uniq {A : Type} [CommRing A] (r : ℕ) (H lam : A) (P : A[X]) (h : H ^ (r + 1) = 0)
    (hP : IsObstructionChern r H lam P) : P = Q r H lam := by
  have h1 := Q_spec r H lam h
  unfold IsObstructionChern at h1 hP
  exact (monic_X_sub_C lam).isRegular.right (hP.trans h1.symm)

lemma pow_lam {A : Type} [CommRing A] (H lam : A) (hl : lam ^ 2 = 0) (i : ℕ) :
    (H - lam) ^ (i + 1) = H ^ (i + 1) - ((i + 1 : ℕ) : A) * (H ^ i * lam) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n : A) + 1) * H ^ n * hl

lemma eval_Q {A : Type} [CommRing A] (r : ℕ) (H lam : A) (hl : lam ^ 2 = 0) :
    (Q r H lam).eval 0 =
      ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam) := by
  have key : ∀ i ∈ Finset.range (r + 1), (H - lam) ^ i * H ^ (r + 1 - 1 - i)
      = H ^ r - (i : A) * (H ^ (r - 1) * lam) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases i with _ | i
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, r = i + 1 + m := ⟨r - (i + 1), by omega⟩
      rw [pow_lam H lam hl]
      have e1 : i + 1 + m + 1 - 1 - (i + 1) = m := by omega
      have e2 : i + 1 + m - 1 = i + m := by omega
      rw [e1, e2]
      ring
  have e : (Q r H lam).eval 0
      = ∑ i ∈ Finset.range (r + 1), (H - lam) ^ i * H ^ (r + 1 - 1 - i) := by
    simp [Q, eval_finsetSum]
  rw [e, Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    Finset.sum_range_id, Nat.choose_two_right]
  simp

lemma ex_ring (r : ℕ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (H lam : A)
    (I : A →ₗ[ℚ] ℚ), H ^ (r + 1) = 0 ∧ lam ^ 2 = 0 ∧ I (H ^ r * lam) = 1 / 24 := by
  let B := AdjoinRoot ((X : ℚ[X]) ^ (r + 1))
  let x : B := AdjoinRoot.root _
  have hx : x ^ (r + 1) = 0 := by
    change (AdjoinRoot.mk _ X) ^ (r + 1) = 0
    rw [← map_pow, AdjoinRoot.mk_self]
  have hx' : x ^ r ≠ 0 := by
    change (AdjoinRoot.mk _ X) ^ r ≠ 0
    rw [← map_pow, Ne, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff]
    intro h
    simpa using h r (Nat.lt_succ_self r)
  obtain ⟨g, hg⟩ : ∃ g : B →ₗ[ℚ] ℚ, g (x ^ r) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx' ((Module.forall_dual_apply_eq_zero_iff ℚ (x ^ r)).1 hc)
  refine ⟨DualNumber B, inferInstance, inferInstance, TrivSqZeroExt.inl x, DualNumber.eps,
    ((1 / 24) * (g (x ^ r))⁻¹) • (g ∘ₗ (TrivSqZeroExt.sndHom B B).restrictScalars ℚ), ?_, ?_, ?_⟩
  · rw [TrivSqZeroExt.inl_pow, hx, TrivSqZeroExt.inl_zero]
  · rw [pow_two, DualNumber.eps_mul_eps]
  · rw [TrivSqZeroExt.inl_pow]
    simp [hg]

lemma obs {A : Type} [CommRing A] (H lam psi : A) (hl : lam ^ 2 = 0) :
    obstruction (Q 3 H lam) lam psi
      = 6 * H ^ 2 + 4 * H * psi + psi ^ 2 - lam * (4 * H + psi) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hl' : (C lam : A[X]) ^ 2 = 0 := by rw [← C_pow, hl, C_0]
  set p2 : A := 4 * H - 3 * lam with hp2
  set p1 : A := 6 * H ^ 2 - 8 * H * lam with hp1
  set p0 : A := 4 * H ^ 3 - 6 * H ^ 2 * lam with hp0
  set a := lam + psi with ha
  have hQ : Q 3 H lam = X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 := by
    simp only [Q, Finset.sum_range_succ, Finset.sum_range_zero, hp2, hp1, hp0, map_sub, map_mul,
      map_pow, map_ofNat]
    norm_num
    linear_combination (3 * X + 4 * C H - C lam) * hl'
  have h := (div_modByMonic_unique (f := Q 3 H lam)
    (X ^ 2 + C (p2 + a) * X + C (p1 + a * p2 + a ^ 2))
    (C (p0 + a * (p1 + a * p2 + a ^ 2))) (monic_X_sub_C a) ⟨by
      rw [hQ]; simp only [map_add, map_mul, map_pow]; ring, by
      rw [degree_X_sub_C]; exact degree_C_lt⟩).1
  unfold obstruction
  rw [h]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, hp2, hp1, ha]
  linear_combination (-2 : A) * hl

lemma part1 {A : Type} [CommRing A] (r : ℕ) (H lam : A) (hH : H ^ (r + 1) = 0) (hl : lam ^ 2 = 0) :
    (∃! P : A[X], IsObstructionChern r H lam P) ∧
    ∀ P : A[X], IsObstructionChern r H lam P →
      P.Monic ∧ (Nontrivial A → P.natDegree = r) ∧
      P.eval 0 = ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam) := by
  refine ⟨⟨Q r H lam, Q_spec r H lam hH, fun P hP => uniq r H lam P hH hP⟩, fun P hP => ?_⟩
  have hm : P.Monic := by
    refine (monic_X_sub_C lam).of_mul_monic_right ?_
    rw [show P * (X - C lam) = _ from hP]
    exact (monic_X_add_C _).pow _
  refine ⟨hm, fun _ => ?_, ?_⟩
  · have h := congrArg natDegree (show P * (X - C lam) = _ from hP)
    rw [hm.natDegree_mul (monic_X_sub_C lam), (monic_X_add_C _).natDegree_pow,
      natDegree_X_sub_C, natDegree_X_add_C] at h
    omega
  · rw [uniq r H lam P hH hP, eval_Q r H lam hl]

lemma part2 {A : Type} [CommRing A] [Algebra ℚ A] (r : ℕ) (H lam : A) (I : A →ₗ[ℚ] ℚ) (P : A[X])
    (hr : 1 ≤ r) (hH : H ^ (r + 1) = 0) (hl : lam ^ 2 = 0) (hI : I (H ^ r * lam) = 1 / 24)
    (hP : IsObstructionChern r H lam P) :
    I (H * P.eval 0) = -(r * (r + 1) : ℚ) / 48 := by
  rw [uniq r H lam P hH hP, eval_Q r H lam hl]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h : H * (((m + 1 + 1 : ℕ) : A) * H ^ (m + 1)
      - (((m + 1 + 1).choose 2 : ℕ) : A) * (H ^ (m + 1 - 1) * lam))
      = -(((m + 1 + 1).choose 2 : ℕ) • (H ^ (m + 1) * lam)) := by
    rw [nsmul_eq_mul, Nat.add_sub_cancel]
    linear_combination ((m + 1 + 1 : ℕ) : A) * hH
  rw [h, map_neg, map_nsmul, hI, nsmul_eq_mul, Nat.cast_choose_two]
  push_cast
  ring

lemma part3 (r k : ℕ) (e : Fin k → ℕ) :
    dimGhost r k e = virtualDim r 1 (∑ i, e i) + (r - k) := by
  simp only [dimGhost, dimRational, virtualDim, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma part4 {A : Type} [CommRing A] [Algebra ℚ A] (H lam psi : A) (P : A[X])
    (hH : H ^ 4 = 0) (hl : lam ^ 2 = 0) (hP : IsObstructionChern 3 H lam P) :
    obstruction P lam psi = 6 * H ^ 2 + 4 * H * psi + psi ^ 2 - lam * (4 * H + psi) ∧
    ∀ (I : A →ₗ[ℚ] ℚ) (gam : A) (d N : ℚ),
      I (H ^ 2 * gam) = 0 → I (H * psi * gam) = 0 → I (psi ^ 2 * gam) = 0 →
      I (lam * H * gam) = d * N / 24 → I (lam * psi * gam) = -2 * N / 24 →
        I (obstruction P lam psi * gam) = -(2 * d - 1) * N / 12 := by
  have h0 := obs H lam psi hl
  rw [← uniq 3 H lam P hH hP] at h0
  refine ⟨h0, fun I gam d N h1 h2 h3 h4 h5 => ?_⟩
  have h : obstruction P lam psi * gam = (6 : ℚ) • (H ^ 2 * gam) + (4 : ℚ) • (H * psi * gam)
      + psi ^ 2 * gam - (4 : ℚ) • (lam * H * gam) - lam * psi * gam := by
    rw [h0]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [h]
  simp only [map_add, map_sub, map_smul, h1, h2, h3, h4, h5, smul_eq_mul]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_83672.main := by
  refine ⟨fun _ _ r H lam _ hH hl => OMA_Helpers.part1 r H lam hH hl,
    fun _ _ _ r H lam I P hr hH hl hI hP => OMA_Helpers.part2 r H lam I P hr hH hl hI hP,
    OMA_Helpers.ex_ring, OMA_Helpers.part3,
    fun _ _ _ H lam psi P hH hl hP => OMA_Helpers.part4 H lam psi P hH hl hP⟩
