import OMAStatements.S_mo_233083
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace OMA.Mo233083Proof

open OMA.S_mo_233083
open scoped BigOperators Matrix

private lemma dim_count (n : ℕ) (hn : 3 ≤ n) :
    dimSym2 n = 2 * n + dimIdealQuadrics n := by
  have h : n + 1 = (n - 3) + 4 := by omega
  unfold dimSym2 dimIdealQuadrics
  rw [h, Nat.mul_add]
  omega

private lemma dim_grass (n : ℕ) (hn : 4 ≤ n) :
    dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) ∧
    (dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 ↔ n = 4) ∧
    (5 ≤ n → n ^ 2 < dimGrassmannian (dimIdealQuadrics n) (dimSym2 n)) := by
  have he : n * (n - 3) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h]
    · have hh : (n - 3) % 2 = 0 := by omega
      simp [hh]
  have hdiv : n * (n - 3) / 2 * 2 = n * (n - 3) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
  have hg : dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) := by
    rw [dimGrassmannian, dim_count n (by omega), Nat.add_sub_cancel]
    unfold dimIdealQuadrics
    calc
      _ = (n * (n - 3) / 2 * 2) * n := by ac_rfl
      _ = _ := by rw [hdiv]; ring
  have hp : 0 < n ^ 2 := pow_pos (by omega) _
  refine ⟨hg, ?_, ?_⟩
  · rw [hg]
    constructor
    · intro h
      have hh : n ^ 2 * (n - 3) = n ^ 2 * 1 := by simpa using h
      have := Nat.eq_of_mul_eq_mul_left hp hh
      omega
    · rintro rfl
      decide
  · intro h
    rw [hg]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < n - 3 by omega) hp

private lemma jacobi_det (μ u v : ℚ) :
    det4 (jacobiPencilMat μ u v) = (u ^ 2 - μ ^ 2 * v ^ 2) * (v ^ 2 - μ ^ 2 * u ^ 2) := by
  set A := jacobiPencilMat μ u v
  have e00 : A 0 0 = u := rfl
  have e01 : A 0 1 = 0 := rfl
  have e02 : A 0 2 = μ * v := rfl
  have e03 : A 0 3 = 0 := rfl
  have e10 : A 1 0 = 0 := rfl
  have e11 : A 1 1 = v := rfl
  have e12 : A 1 2 = 0 := rfl
  have e13 : A 1 3 = μ * u := rfl
  have e20 : A 2 0 = μ * v := rfl
  have e21 : A 2 1 = 0 := rfl
  have e22 : A 2 2 = u := rfl
  have e23 : A 2 3 = 0 := rfl
  have e30 : A 3 0 = 0 := rfl
  have e31 : A 3 1 = μ * u := rfl
  have e32 : A 3 2 = 0 := rfl
  have e33 : A 3 3 = v := rfl
  simp only [det4, e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23,
    e30, e31, e32, e33]
  ring

private lemma jacobi_roots (μ : ℚ) :
    (μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1) ↔
      (μ ≠ -μ ∧ μ * μ ≠ 1 ∧ μ * (-μ) ≠ 1) := by
  constructor
  · rintro ⟨h0, h1, hm1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply h0
      linarith
    · intro h
      rcases mul_self_eq_one_iff.mp h with rfl | rfl
      · exact h1 rfl
      · exact hm1 rfl
    · intro h
      nlinarith [mul_self_nonneg μ]
  · rintro ⟨h0, h1, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply h0
      linarith
    · intro h
      subst μ
      norm_num at h1
    · intro h
      subst μ
      norm_num at h1

private abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℚ

private lemma sum5_eq (f : Fin 5 → ℚ) :
    sum5 f = ∑ i, f i := by
  simp only [sum5, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma mul_matrix (g h : Mat5) : mul5 g h = g * h := by
  funext i j
  simp only [mul5, Matrix.mul_apply, sum5_eq]

private lemma conj_matrix (g M : Mat5) :
    conj5 g M = g * (M * gᵀ) := by
  funext i j
  simp only [conj5, Matrix.mul_apply, Matrix.transpose_apply, sum5_eq,
    Finset.mul_sum, mul_assoc]

private lemma conj_skew (g M : Mat5) (hM : IsSkew5 M) :
    IsSkew5 (conj5 g M) := by
  rcases hM with ⟨hd, hs⟩
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h30 := hs 3 0
  have h31 := hs 3 1
  have h32 := hs 3 2
  have h40 := hs 4 0
  have h41 := hs 4 1
  have h42 := hs 4 2
  have h43 := hs 4 3
  constructor
  · intro i
    simp only [conj5, sum5, hd, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43]
    ring
  · intro i j
    simp only [conj5, sum5, hd, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43]
    ring

private lemma pf0 (M : Fin 5 → Fin 5 → ℚ) :
    pfaff5 M 0 = M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 := rfl

private lemma pf1 (M : Fin 5 → Fin 5 → ℚ) :
    pfaff5 M 1 = -(M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3) := rfl

private lemma pf2 (M : Fin 5 → Fin 5 → ℚ) :
    pfaff5 M 2 = M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3 := rfl

private lemma pf3 (M : Fin 5 → Fin 5 → ℚ) :
    pfaff5 M 3 = -(M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2) := rfl

private lemma pf4 (M : Fin 5 → Fin 5 → ℚ) :
    pfaff5 M 4 = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := rfl

private lemma fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma pfaff_kernel (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) (i : Fin 5) :
    sum5 (fun j => M i j * pfaff5 M j) = 0 := by
  rcases hM with ⟨hd, hs⟩
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h30 := hs 3 0
  have h31 := hs 3 1
  have h32 := hs 3 2
  have h40 := hs 4 0
  have h41 := hs 4 1
  have h42 := hs 4 2
  have h43 := hs 4 3
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [sum5, pf0, pf1, pf2, pf3, pf4, hd, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] <;>
    ring

private lemma equiv_matrix (g : Mat5) (δ : ℚ) :
    IsPfaffEquiv5 g δ ↔ ∀ M : Mat5, IsSkew5 M →
      gᵀ *ᵥ pfaff5 (conj5 g M) = δ • pfaff5 M := by
  constructor
  · intro h M hM
    funext j
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← sum5_eq,
      Pi.smul_apply, smul_eq_mul] using h M hM j
  · intro h M hM j
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← sum5_eq,
      Pi.smul_apply, smul_eq_mul] using congrFun (h M hM) j

private lemma conj_sum (g M : Fin 5 → Fin 5 → ℚ) (i j : Fin 5) :
    conj5 g M i j = ∑ p, g i p * (∑ q, g j q * M p q) := by
  simp only [conj5, sum5_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

private lemma diag_equiv (d : Fin 5 → ℚ) :
    IsPfaffEquiv5 (diag5 d) (d 0 * d 1 * d 2 * d 3 * d 4) := by
  intro M _ j
  have hd (i : Fin 5) (f : Fin 5 → ℚ) :
      (∑ k, diag5 d i k * f k) = d i * f i := by
    simp [diag5, ite_mul]
  have hc (i j : Fin 5) : conj5 (diag5 d) M i j = d i * (d j * M i j) := by
    simp only [conj_sum, hd]
  have ht (k : Fin 5) : diag5 d k j = diag5 d j k := by
    by_cases h : k = j
    · subst k
      rfl
    · simp [diag5, h, Ne.symm h]
  rw [sum5_eq]
  simp only [ht, hd]
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pf0, pf1, pf2, pf3, pf4, hc] <;> ring

private lemma shear_sum (a b : Fin 5) (t : ℚ) (i : Fin 5) (f : Fin 5 → ℚ) :
    (∑ k, shear5 a b t i k * f k) = f i + (if i = a then t * f b else 0) := by
  by_cases h : i = a <;>
    simp [shear5, h, add_mul, Finset.sum_add_distrib, ite_mul]

private lemma conj_shear (a b : Fin 5) (t : ℚ)
    (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) (i j : Fin 5) :
    conj5 (shear5 a b t) M i j =
      M i j + (if i = a then t * M b j else 0) + (if j = a then t * M i b else 0) := by
  simp only [conj_sum, shear_sum]
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [hi, hj, hM.1, add_comm]

set_option maxHeartbeats 2000000 in
private lemma shear_equiv (a b : Fin 5) (hab : a ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 a b t) 1 := by
  intro M hM j
  have ht (k : Fin 5) : shear5 a b t k j = shear5 b a t j k := by
    simp only [shear5, eq_comm, and_comm]
  rw [sum5_eq]
  simp only [ht, shear_sum, one_mul]
  have hc := conj_shear a b t M hM
  rcases hM with ⟨hd, hs⟩
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h30 := hs 3 0
  have h31 := hs 3 1
  have h32 := hs 3 2
  have h40 := hs 4 0
  have h41 := hs 4 1
  have h42 := hs 4 2
  have h43 := hs 4 3
  clear ht
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
  all_goals try (exact (hab rfl).elim)
  all_goals rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  all_goals
    norm_num [pf0, pf1, pf2, pf3, pf4, hc, hd, h10, h20, h21, h30, h31,
      h32, h40, h41, h42, h43, Fin.ext_iff] <;> ring

private lemma conj_mul (g h M : Mat5) :
    conj5 (mul5 g h) M = conj5 g (conj5 h M) := by
  simp only [mul_matrix, conj_matrix, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

private lemma mul_equiv (g h : Mat5) (δ ε : ℚ)
    (hg : IsPfaffEquiv5 g δ) (hh : IsPfaffEquiv5 h ε) : IsPfaffEquiv5 (mul5 g h) (δ * ε) := by
  apply (equiv_matrix _ _).2
  intro M hM
  rw [conj_mul, mul_matrix, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    (equiv_matrix _ _).1 hg _ (conj_skew h M hM), Matrix.mulVec_smul,
    (equiv_matrix _ _).1 hh _ hM, smul_smul]

private lemma zero_iff (g gInv M : Mat5) (δ : ℚ) (hM : IsSkew5 M)
    (hInv : mul5 g gInv = id5) (he : IsPfaffEquiv5 g δ) (hδ : δ ≠ 0) :
    (∀ j, pfaff5 M j = 0) ↔ ∀ k, pfaff5 (conj5 g M) k = 0 := by
  have hi : g * gInv = 1 := by
    rw [mul_matrix] at hInv
    exact hInv
  have ht : gInvᵀ * gᵀ = 1 := by
    rw [← Matrix.transpose_mul, hi, Matrix.transpose_one]
  have heq := (equiv_matrix _ _).1 he M hM
  constructor
  · intro hz
    have hp : pfaff5 M = 0 := funext hz
    rw [hp, smul_zero] at heq
    have hw := congrArg (fun v => gInvᵀ *ᵥ v) heq
    rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec, Matrix.mulVec_zero] at hw
    exact congrFun hw
  · intro hz j
    have hj := he M hM j
    simp only [sum5, hz, mul_zero, add_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left hδ

private lemma klein_skew (lam : ℚ) (x : Fin 5 → ℚ) : IsSkew5 (kleinMat lam x) := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (neg_zero : -(0 : ℚ) = 0).symm | exact (neg_neg _).symm

private lemma klein_pf (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) :
    pfaff5 (kleinMat lam x) i =
      x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i := by
  fin_cases i
  · change x 4 * x 1 - (lam * x 2) * (lam * x 3) + (-(lam * x 0)) * x 0 =
      x 1 * x 4 - lam ^ 2 * x 2 * x 3 - lam * x 0 * x 0
    ring
  · change -((lam * x 1) * x 1 - (-(lam * x 4)) * (lam * x 3) + (-x 2) * x 0) =
      x 2 * x 0 - lam ^ 2 * x 3 * x 4 - lam * x 1 * x 1
    ring
  · change x 3 * x 1 - (-(lam * x 4)) * (-(lam * x 0)) + (-x 2) * (lam * x 2) =
      x 3 * x 1 - lam ^ 2 * x 4 * x 0 - lam * x 2 * x 2
    ring
  · change -(x 3 * (lam * x 3) - (lam * x 1) * (-(lam * x 0)) + (-x 2) * x 4) =
      x 4 * x 2 - lam ^ 2 * x 0 * x 1 - lam * x 3 * x 3
    ring
  · change x 3 * x 0 - (lam * x 1) * (lam * x 2) + (-(lam * x 4)) * x 4 =
      x 0 * x 3 - lam ^ 2 * x 1 * x 2 - lam * x 4 * x 4
    ring

private lemma klein_shift (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) :
    pfaff5 (kleinMat lam (shift5 x)) i = pfaff5 (kleinMat lam x) (i + 1) := by
  simp only [klein_pf]
  fin_cases i <;> rfl

private lemma klein_independent (lam : ℚ) (hl : lam ≠ 0) (c : Fin 5 → ℚ)
    (h : ∀ x : Fin 5 → ℚ, sum5 (fun i => c i * pfaff5 (kleinMat lam x) i) = 0)
    (i : Fin 5) : c i = 0 := by
  specialize h (fun j => if j = i then 1 else 0)
  fin_cases i <;>
    simp [sum5, klein_pf, mul_eq_zero, hl] at h <;> exact h

private lemma klein_boundary (x : Fin 5 → ℚ) :
    (∀ i : Fin 5, pfaff5 (kleinMat 0 x) i = 0) ↔ ∃ k : Fin 5, onNeronLine5 k x := by
  simp only [klein_pf, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero, mul_eq_zero,
    onNeronLine5, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ,
    Fin.exists_fin_zero, and_true, or_false]
  change ((x 1 = 0 ∨ x 4 = 0) ∧ (x 2 = 0 ∨ x 0 = 0) ∧ (x 3 = 0 ∨ x 1 = 0) ∧
    (x 4 = 0 ∨ x 2 = 0) ∧ (x 0 = 0 ∨ x 3 = 0)) ↔
    ((x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) ∨ (x 3 = 0 ∧ x 4 = 0 ∧ x 0 = 0) ∨
      (x 4 = 0 ∧ x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
      (x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0))
  tauto

end OMA.Mo233083Proof

open OMA.S_mo_233083 OMA.Mo233083Proof in
theorem OMA.solution : type_of% @OMA.S_mo_233083.main := by
  refine ⟨⟨dim_count, by decide, ?_, dim_grass⟩,
    ⟨?_, ?_, jacobi_det, jacobi_roots⟩,
    ⟨pfaff_kernel, diag_equiv, shear_equiv, mul_equiv, zero_iff⟩,
    ⟨klein_skew, klein_pf, klein_shift, klein_independent, klein_boundary⟩⟩
  · intro n hn
    have h : 0 < n ^ 2 := pow_pos (by omega) _
    omega
  · intro μ c0 c1 h
    have h0 := h (fun i => if i = 0 then 1 else 0)
    have h1 := h (fun i => if i = 1 then 1 else 0)
    simp [jacobiQ0, jacobiQ1] at h0 h1
    exact ⟨h0, h1⟩
  · intro μ x
    have s0 : shift4 x 0 = x 1 := rfl
    have s1 : shift4 x 1 = x 2 := rfl
    have s2 : shift4 x 2 = x 3 := rfl
    have s3 : shift4 x 3 = x 0 := rfl
    have m0 : modSign4 x 0 = x 0 := rfl
    have m1 : modSign4 x 1 = -x 1 := rfl
    have m2 : modSign4 x 2 = x 2 := rfl
    have m3 : modSign4 x 3 = -x 3 := rfl
    simp only [jacobiQ0, jacobiQ1, s0, s1, s2, s3, m0, m1, m2, m3]
    exact ⟨by ring, by ring, by ring, by ring⟩
