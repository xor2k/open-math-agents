import OMAStatements.S_mo_359178
open OMA.S_mo_359178

open Polynomial

lemma oma_red_q (p : ℂ[X]) : red (q 3 p) = q 2 p := by
  rfl

lemma oma_q_zero (n : ℕ) (p : ℂ[X]) :
    q n p = 0 ↔ (X : ℂ[X]) ^ n ∣ p := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma oma_q_pow (n : ℕ) : q n (X : ℂ[X]) ^ n = 0 := by
  rw [← map_pow, oma_q_zero]

lemma oma_kernel (z : J 3) (hz : red z = 0) :
    ∃ k : J 3, z = q 3 (X : ℂ[X]) ^ 2 * k := by
  obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span
    ({(X : ℂ[X]) ^ 3} : Set ℂ[X]))) z
  change red (q 3 p) = 0 at hz
  change ∃ k : J 3, q 3 p = _ * k
  rw [oma_red_q, oma_q_zero] at hz
  obtain ⟨k, hk⟩ := hz
  exact ⟨q 3 k, by rw [hk, map_mul, map_pow]⟩

lemma oma_six_ne : (6 : J 3) * q 3 (X : ℂ[X]) ^ 2 ≠ 0 := by
  intro h
  have hh : q 3 ((6 : ℂ[X]) * X ^ 2) = 0 := by
    change q 3 (((6 : ℕ) : ℂ[X]) * X ^ 2) = 0
    rw [map_mul, map_pow, map_natCast]
    exact h
  rw [oma_q_zero] at hh
  have hc := (Polynomial.X_pow_dvd_iff.mp hh) 2 (by decide)
  norm_num [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
    Finset.sum_range_succ] at hc

lemma oma_witness {R : Type} [CommRing R] (t : R) (ht : t ^ 2 = 0) :
    punctual (!![0, 0, 0; 1, t, 0; 0, 0, -t] : Mat R)
      (!![0, 0, 0; 0, 0, 0; 1, -t, 0] : Mat R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals linear_combination 2 * ht
  · intro u v k
    fin_cases k <;> norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, pow_succ]
    all_goals try simp (disch := decide) [Matrix.one_apply]
    all_goals linear_combination (2 * u ^ 2) * ht

lemma oma_identity {R : Type} [CommRing R] {C D : Mat R}
    (h : punctual C D) :
    (6 : R) * (C 1 1 * C 1 1 + C 1 2 * C 2 1) = 0 := by
  obtain ⟨hC, hD, hCD, htr⟩ := h
  have c00 := hC 0
  have c10 := hC 1
  have c20 := hC 2
  have d00 := hD 0
  have d10 := hD 1
  have d20 := hD 2
  change C 0 0 = 0 at c00
  change C 1 0 = 1 at c10
  change C 2 0 = 0 at c20
  change D 0 0 = 0 at d00
  change D 1 0 = 0 at d10
  change D 2 0 = 1 at d20
  have hC1 := htr 1 0 0
  have hD1 := htr 0 1 0
  have hC2 := htr 1 0 1
  have h01 := congrArg (fun M : Mat R => M 2 1) hCD
  have h02 := congrArg (fun M : Mat R => M 2 0) hCD
  have h03 := congrArg (fun M : Mat R => M 1 0) hCD
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Matrix.mul_apply,
    pow_succ, c00, c10, c20, d00, d10, d20] at hC1 hD1 hC2 h01 h02 h03
  simp (disch := decide) [Matrix.one_apply] at hC1 hD1
  linear_combination hC2 + 2 * h01 + (5 * C 1 1 - 3 * C 2 2) * hC1 +
    2 * C 2 1 * hD1 + 2 * (C 2 2 - C 1 1) * h02 + 4 * C 2 1 * h03

theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  let t : J 2 := q 2 (X : ℂ[X])
  let s : J 3 := q 3 (X : ℂ[X])
  refine ⟨_, _, oma_witness t (oma_q_pow 2), ?_⟩
  rintro ⟨C, D, hP, hC, hD⟩
  have hb : red (C 1 1) = t := by
    simpa [Matrix.map_apply] using congrArg (fun M : Mat (J 2) => M 1 1) hC
  have he : red (C 1 2) = 0 := by
    simpa [Matrix.map_apply] using congrArg (fun M : Mat (J 2) => M 1 2) hC
  have hc : red (C 2 1) = 0 := by
    simpa [Matrix.map_apply] using congrArg (fun M : Mat (J 2) => M 2 1) hC
  obtain ⟨b, hb'⟩ := oma_kernel (C 1 1 - s) (by rw [map_sub, hb]; exact sub_self t)
  obtain ⟨e, he'⟩ := oma_kernel (C 1 2) he
  obtain ⟨c, hc'⟩ := oma_kernel (C 2 1) hc
  change C 1 1 - s = s ^ 2 * b at hb'
  change C 1 2 = s ^ 2 * e at he'
  change C 2 1 = s ^ 2 * c at hc'
  have hb'' : C 1 1 = s + s ^ 2 * b := by linear_combination hb'
  have hs : s ^ 3 = 0 := oma_q_pow 3
  have hp := oma_identity hP
  rw [hb'', he', hc'] at hp
  apply oma_six_ne
  change (6 : J 3) * s ^ 2 = 0
  linear_combination hp - (12 * b + 6 * s * b ^ 2 + 6 * s * e * c) * hs
