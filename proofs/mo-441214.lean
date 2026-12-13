import OMAStatements.S_mo_441214
import Mathlib

open scoped BigOperators
open OMA.S_mo_441214

namespace OMA.Mo441214

private theorem norm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_zero {k : ℕ} {x : Fin k → ℝ} (h : sqNorm x = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => sq_nonneg (x j))).mp h i
      (Finset.mem_univ i)
  simpa using hi

private theorem row_expand {n : ℕ} (a v : Fin n → ℝ) (x : ℝ) :
    (∑ j, (a j - x * v j)^2) =
      (∑ j, (a j)^2) + sqNorm v * x^2 - 2 * x * (∑ j, a j * v j) := by
  simp only [sqNorm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem shift (q b x z μ : ℝ) (h : 2 * q * z - μ = 2 * b)
    (hc : μ * z = 0) :
    q * x^2 - 2 * x * b = q * z^2 - 2 * z * b + q * (x - z)^2 + μ * x := by
  have hs : 2 * q * z - 2 * b = μ := by linarith
  calc
    _ = q * z^2 - 2 * z * b + q * (x - z)^2 +
        (2 * q * z - 2 * b) * (x - z) := by ring
    _ = _ := by rw [hs, mul_sub, hc, sub_zero]

private theorem row_shift {n : ℕ} (a v : Fin n → ℝ) (x z μ : ℝ)
    (h : 2 * sqNorm v * z - μ = 2 * (∑ j, a j * v j)) (hc : μ * z = 0) :
    (∑ j, (a j - x * v j)^2) =
      (∑ j, (a j - z * v j)^2) + sqNorm v * (x - z)^2 + μ * x := by
  rw [row_expand, row_expand]
  linarith only [shift (sqNorm v) (∑ j, a j * v j) x z μ h hc]

private theorem cost_shift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u z : Fin m → ℝ) (v : Fin n → ℝ) (μ : Fin m → ℝ)
    (h : ∀ i, 2 * sqNorm v * z i - μ i = 2 * A.mulVec v i)
    (hc : ∀ i, μ i * z i = 0) :
    frobSq (A - rankOne u v) =
      frobSq (A - rankOne z v) + sqNorm v * sqNorm (u - z) + ∑ i, μ i * u i := by
  simp only [frobSq, rankOne, Matrix.sub_apply, Matrix.of_apply, sqNorm, Pi.sub_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    row_shift (A i) v (u i) (z i) (μ i) (h i) (hc i)

private theorem swap_cost {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A.transpose - rankOne v u) = frobSq (A - rankOne u v) := by
  simp only [frobSq, rankOne, Matrix.sub_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem v_identity {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hu : sqNorm u ≠ 0) :
    frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
  have h (j : Fin n) : 2 * sqNorm u * optV A u j - (0 : Fin n → ℝ) j =
      2 * A.transpose.mulVec u j := by
    simp only [optV, Pi.zero_apply, sub_zero]
    field_simp
  simpa only [swap_cost, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    using cost_shift A.transpose v (optV A u) u 0 h (fun j => zero_mul _)

private theorem v_reduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (hu : sqNorm u ≠ 0) :
    frobSq (A - rankOne u (optV A u)) =
      frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u := by
  rw [← swap_cost A u (optV A u)]
  unfold frobSq
  rw [Finset.sum_comm (f := fun i j => A i j ^ 2)]
  simp only [rankOne, Matrix.sub_apply, Matrix.of_apply, sqNorm, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i, (A.transpose j i - optV A u j * u i)^2) =
    (∑ i, A.transpose j i ^ 2) - A.transpose.mulVec u j ^ 2 / sqNorm u
  rw [row_expand (fun i => A.transpose j i) u]
  change (∑ i, A.transpose j i ^ 2) + sqNorm u * (optV A u j)^2 -
    2 * optV A u j * A.transpose.mulVec u j = _
  unfold optV
  field_simp
  <;> ring

private theorem kkt_scalar (q b : ℝ) (hq : 0 < q) :
    2 * q * (max b 0 / q) - 2 * max (-b) 0 = 2 * b ∧
    0 ≤ max b 0 / q ∧ 0 ≤ 2 * max (-b) 0 ∧
    (2 * max (-b) 0) * (max b 0 / q) = 0 := by
  refine ⟨?_, div_nonneg (le_max_right _ _) hq.le,
    mul_nonneg (by norm_num) (le_max_right _ _), ?_⟩
  · by_cases hb : 0 ≤ b
    · rw [max_eq_left hb, max_eq_right (by linarith : -b ≤ 0)]
      field_simp
      ring
    · rw [max_eq_right (le_of_not_ge hb), max_eq_left (by linarith : 0 ≤ -b)]
      simp
  · by_cases hb : 0 ≤ b
    · simp [max_eq_right (by linarith : -b ≤ 0)]
    · simp [max_eq_right (le_of_not_ge hb)]

private theorem kkt_unique_scalar (q b x μ : ℝ) (hq : 0 < q)
    (hs : 2 * q * x - μ = 2 * b) (hx : 0 ≤ x) (hμ : 0 ≤ μ) (hc : μ * x = 0) :
    x = max b 0 / q ∧ μ = 2 * max (-b) 0 := by
  rcases mul_eq_zero.mp hc with hm | hz
  · have hb : 0 ≤ b := by linarith [mul_nonneg hq.le hx]
    rw [max_eq_left hb, max_eq_right (by linarith : -b ≤ 0)]
    constructor
    · apply (eq_div_iff hq.ne').2
      linarith
    · linarith
  · have hb : b ≤ 0 := by simp [hz] at hs; linarith
    rw [hz, max_eq_right hb, max_eq_left (by linarith : 0 ≤ -b), zero_div]
    constructor
    · rfl
    · simp [hz] at hs
      linarith

private theorem norm_scale {k : ℕ} (c : ℝ) (x : Fin k → ℝ) :
    sqNorm (c • x) = c^2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

private theorem rank_scale {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    rankOne (c • u) (c⁻¹ • v) = rankOne u v := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem v_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (c : ℝ) (hc : c ≠ 0) :
    optV A (c • u) = c⁻¹ • optV A u := by
  funext j
  simp only [optV, norm_scale, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : sqNorm u = 0
  · simp [h]
  · field_simp

private theorem u_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    optU A (c • v) = c⁻¹ • optU A v := by
  funext i
  simp only [optU, norm_scale, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hm : max (c * A.mulVec v i) 0 = c * max (A.mulVec v i) 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg (A.mulVec v i) 0 hc.le).symm
  rw [hm]
  by_cases h : sqNorm v = 0
  · simp [h]
  · field_simp

private theorem rank_mul {m n : ℕ} (u : Fin m → ℝ) (v w : Fin n → ℝ) (i : Fin m) :
    (rankOne u v).mulVec w i = u i * ∑ j, v j * w j := by
  rw [Matrix.mulVec_apply]
  change (∑ j, (u i * v j) * w j) = _
  simp only [Finset.mul_sum, mul_assoc]

private theorem rank_transpose {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (rankOne u v).transpose = rankOne v u := by
  ext i j
  simp only [Matrix.transpose_apply, rankOne, Matrix.of_apply, mul_comm]

end OMA.Mo441214

open OMA.Mo441214

theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  have partV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
      (v : Fin n → ℝ) (hu : sqNorm u ≠ 0) :
      frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) := by
    rw [v_identity A u v hu]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have partU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
      (hv : sqNorm v ≠ 0) :
      (∀ i, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i) ∧
      (∀ i, 0 ≤ optU A v i) ∧ (∀ i, 0 ≤ optMu A v i) ∧
      (∀ i, optMu A v i * optU A v i = 0) :=
    let h i := kkt_scalar (sqNorm v) (A.mulVec v i) (lt_of_le_of_ne (norm_nonneg v) hv.symm)
    ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1,
      fun i => (h i).2.2.2⟩
  have partUmin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
      (hv : sqNorm v ≠ 0) (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) :
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
          ∑ i, optMu A v i * u i ∧
      frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v) := by
    obtain ⟨hs, _, hm, hc⟩ := partU A v hv
    have he := cost_shift A u (optU A v) v (optMu A v) hs hc
    refine ⟨he, ?_⟩
    rw [he, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hu i)))
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n A u v hu
    refine ⟨v_identity A u v hu, v_reduced A u hu, partV A u v hu, ?_⟩
    constructor
    · intro he
      have hz : sqNorm u * sqNorm (v - optV A u) = 0 := by
        linarith only [he, v_identity A u v hu]
      exact sub_eq_zero.mp (norm_zero ((mul_eq_zero.mp hz).resolve_left hu))
    · rintro rfl
      rfl
  · intro m n A v hv
    obtain ⟨hs, hu, hm, hc⟩ := partU A v hv
    refine ⟨hs, hu, hm, Finset.sum_eq_zero fun i _ => hc i, partUmin A v hv, ?_⟩
    intro u μ hstat hpos hmu hsum
    have hz i := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => mul_nonneg (hmu j) (hpos j))).mp
      hsum i (Finset.mem_univ i)
    have h i := kkt_unique_scalar (sqNorm v) (A.mulVec v i) (u i) (μ i)
      (lt_of_le_of_ne (norm_nonneg v) hv.symm) (hstat i) (hpos i) (hmu i) (hz i)
    exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  · intro m n A u v hu hv hz
    exact ⟨partV A (optU A v) v hz, (partUmin A v hv u hu).2⟩
  · intro m n A u v c hc
    refine ⟨rank_scale u v c hc.ne', v_scale A u c hc.ne', u_scale A v c hc, ?_⟩
    rw [u_scale A v c hc]
    simpa only [inv_inv] using rank_scale (optU A v) v c⁻¹ (inv_ne_zero hc.ne')
  · intro m n u₀ v₀ v hu hnorm hd
    dsimp only
    have hv : sqNorm v ≠ 0 := by
      intro hz
      have hzero := norm_zero hz
      simp [hzero] at hd
    let c := (∑ j, v₀ j * v j) / sqNorm v
    have hc : 0 < c := div_pos hd (lt_of_le_of_ne (norm_nonneg v) hv.symm)
    have hstepU : optU (rankOne u₀ v₀) v = c • u₀ := by
      funext i
      simp only [optU, rank_mul, max_eq_left (mul_nonneg (hu i) hd.le),
        Pi.smul_apply, smul_eq_mul, c]
      ring
    have hstepV : optV (rankOne u₀ v₀) u₀ = v₀ := by
      funext j
      rw [optV, rank_transpose, rank_mul]
      have hsum : (∑ i, u₀ i * u₀ i) = sqNorm u₀ := by simp only [sqNorm, pow_two]
      rw [hsum]
      exact mul_div_cancel_right₀ _ hnorm
    have hr : rankOne (optU (rankOne u₀ v₀) v)
        (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v)) = rankOne u₀ v₀ := by
      rw [hstepU, v_scale _ _ _ hc.ne', hstepV, rank_scale _ _ _ hc.ne']
    exact ⟨hr, by rw [hr, sub_self]; simp [frobSq]⟩
