import OMAStatements.S_arxiv_2106_04818
import Mathlib

open OMA.S_arxiv_2106_04818

private lemma two_ne_zero_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 1) : (2 : F) ≠ 0 := by
  intro h2
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hadd : addOrderOf (1 : F) ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    simpa [two_nsmul] using h2
  have hne1 : addOrderOf (1 : F) ≠ 1 := by
    intro ho
    have h0 : 1 • (1 : F) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ho])
    simp only [one_nsmul] at h0
    exact h1 h0
  have ho2 : addOrderOf (1 : F) = 2 := by
    have hne0 : addOrderOf (1 : F) ≠ 0 := by
      intro h0
      rw [h0] at hadd
      exact absurd hadd (by norm_num)
    have hle : addOrderOf (1 : F) ≤ 2 := Nat.le_of_dvd (by norm_num) hadd
    omega
  have hdvd : 2 ∣ Fintype.card F := ho2 ▸ addOrderOf_dvd_card
  omega

private lemma xm_pow {F : Type*} [Field F] (ζ : F) (k : ℕ) :
    xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private lemma xm_mul_zm_sq {F : Type*} [Field F] (ζ : F) :
    (xm ζ * zm) ^ 2 = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]

private lemma xm_mul_zm_pow_two_mul {F : Type*} [Field F] (ζ : F) (k : ℕ) :
    (xm ζ * zm) ^ (2 * k) = (ζ ^ k) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [pow_mul, xm_mul_zm_sq, smul_pow, one_pow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq4 h2n h2n1 hζ
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq4
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h4_dvd : 2 ^ 2 ∣ Fintype.card F - 1 := by omega
  have hn2 : 2 ≤ n := by
    by_contra hn
    push Not at hn
    have hdvd : 2 ^ (n + 1) ∣ 2 ^ 2 := Nat.pow_dvd_pow 2 (by omega)
    exact h2n1 (hdvd.trans h4_dvd)
  have hn1 : 1 ≤ n := by omega
  have hpow_n : ζ ^ (2 ^ n) = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have h2n_eq : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hpow_half : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : (ζ ^ (2 ^ (n - 1))) ^ 2 = 1 := by
      rw [← pow_mul, ← h2n_eq, hpow_n]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso
      have hdvd : orderOf ζ ∣ 2 ^ (n - 1) := orderOf_dvd_of_pow_eq_one h1
      rw [hζ] at hdvd
      have hle : 2 ^ n ≤ 2 ^ (n - 1) := Nat.le_of_dvd (by positivity) hdvd
      have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · exact hm1
  have hpow_xz_n : (xm ζ * zm) ^ (2 ^ n) = -(1 : Matrix (Fin 2) (Fin 2) F) := by
    have h2n_eq' : 2 ^ n = 2 * 2 ^ (n - 1) := by linarith [h2n_eq]
    rw [h2n_eq', xm_mul_zm_pow_two_mul, hpow_half, neg_one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. xy is central
    intro g
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · -- 2. z is conjugate to x^(2^(n-1))
    let g_mat : Matrix (Fin 2) (Fin 2) F := !![1, -1; 1, 1]
    let g_inv : Matrix (Fin 2) (Fin 2) F := !![(2 : F)⁻¹, (2 : F)⁻¹; -(2 : F)⁻¹, (2 : F)⁻¹]
    have hg1 : g_mat * g_inv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g_mat, g_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> ring
    have hg2 : g_inv * g_mat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g_mat, g_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> ring
    refine ⟨⟨g_mat, g_inv, hg1, hg2⟩, ?_⟩
    rw [xm_pow, hpow_half]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g_mat, g_inv, zm, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · -- 3. orderOf (xz) = 2^(n+1)
    have hpow_succ : (xm ζ * zm) ^ (2 ^ (n + 1)) = 1 := by
      rw [pow_succ', xm_mul_zm_pow_two_mul, hpow_n, one_smul]
    have hdvd : orderOf (xm ζ * zm) ∣ 2 ^ (n + 1) := orderOf_dvd_of_pow_eq_one hpow_succ
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk_le, hk_eq⟩
    by_cases hk : k = n + 1
    · rw [hk_eq, hk]
    · exfalso
      have hk_le_n : k ≤ n := by omega
      have hdvd_n : orderOf (xm ζ * zm) ∣ 2 ^ n := by
        rw [hk_eq]
        exact Nat.pow_dvd_pow 2 hk_le_n
      have h1 : (xm ζ * zm) ^ (2 ^ n) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_n
      rw [hpow_xz_n] at h1
      have h00 := congr_arg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 0) h1
      simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      apply h2_ne
      calc (2 : F) = 1 + 1 := by ring
        _ = 0 := by linear_combination -h00
  · -- 4. (xz)^(2^n + 1) = -xz
    rw [pow_succ, hpow_xz_n, neg_one_mul]
  · -- 5. xz is conjugate to -xz
    let g_mat : Matrix (Fin 2) (Fin 2) F := !![-1, 0; 0, 1]
    have hg : g_mat * g_mat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g_mat, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨⟨g_mat, g_mat, hg, hg⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g_mat, xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
