import OMAStatements.S_mo_448003
import Mathlib

namespace OMA.P_mo_448003

open OMA.S_mo_448003

/-- the four diagonals of the cube -/
def u (k : Fin 4) (i : Fin 3) : ℝ := if k.val = 0 ∨ k.val = i.val + 1 then 1 else -1

/-- the rank one matrices `u_k u_k^T` -/
def A (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u k i * u k j

/-- the four maximisers: `9` at place `j`, `1` elsewhere -/
noncomputable def p (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k => if k = j then (9 : ℝ) else 1)

/-- the eigenvectors -/
noncomputable def uE (j : Fin 4) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u j)

/-- the operator of the question -/
noncomputable def T (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (∑ i, ((y i : ℝ) : ℝ) • A i)

lemma cs4 (p0 p1 p2 p3 q0 q1 q2 q3 : ℝ) :
    (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3) ^ 2 ≤
      (p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by
  nlinarith [sq_nonneg (p0 * q1 - p1 * q0), sq_nonneg (p0 * q2 - p2 * q0),
    sq_nonneg (p0 * q3 - p3 * q0), sq_nonneg (p1 * q2 - p2 * q1),
    sq_nonneg (p1 * q3 - p3 * q1), sq_nonneg (p2 * q3 - p3 * q2)]

/-- the quartic `sum_k (u_k . v)^4` is at most `28/3 |v|^4` -/
lemma quartic (v0 v1 v2 : ℝ) :
    (v0 + v1 + v2) ^ 4 + (v0 - v1 - v2) ^ 4 + (-v0 + v1 - v2) ^ 4 + (-v0 - v1 + v2) ^ 4 ≤
      28 / 3 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (v0 ^ 2 - v1 ^ 2), sq_nonneg (v0 ^ 2 - v2 ^ 2),
    sq_nonneg (v1 ^ 2 - v2 ^ 2)]

lemma chain (W X V P Qa Qb : ℝ) (hW0 : 0 ≤ W) (hX0 : 0 ≤ X) (hV0 : 0 ≤ V) (hP0 : 0 ≤ P)
    (hQb0 : 0 ≤ Qb) (h1 : W ^ 2 ≤ X * P) (h2 : P ^ 2 ≤ Qa * Qb)
    (h3 : Qa ≤ 28 / 3 * V ^ 2) (h4 : Qb ≤ 28 / 3 * W ^ 2) : W ≤ 28 / 3 * X * V := by
  have h5 : W ^ 2 * W ^ 2 ≤ (28 / 3 * X * V) ^ 2 * W ^ 2 := by
    calc W ^ 2 * W ^ 2 ≤ (X * P) * (X * P) :=
          mul_le_mul h1 h1 (by positivity) (by positivity)
      _ = X ^ 2 * P ^ 2 := by ring
      _ ≤ X ^ 2 * (Qa * Qb) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ X ^ 2 * ((28 / 3 * V ^ 2) * (28 / 3 * W ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 hQb0 (by positivity)) (by positivity)
      _ = (28 / 3 * X * V) ^ 2 * W ^ 2 := by ring
  rcases hW0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h6 : W ^ 2 ≤ (28 / 3 * X * V) ^ 2 :=
      le_of_mul_le_mul_right h5 (by positivity)
    exact (sq_le_sq₀ hW0 (by positivity)).mp h6

lemma core (x0 x1 x2 x3 v0 v1 v2 a0 a1 a2 a3 w0 w1 w2 : ℝ)
    (ha0 : a0 = v0 + v1 + v2) (ha1 : a1 = v0 - v1 - v2) (ha2 : a2 = -v0 + v1 - v2)
    (ha3 : a3 = -v0 - v1 + v2)
    (hw0 : w0 = x0 * a0 + x1 * a1 - x2 * a2 - x3 * a3)
    (hw1 : w1 = x0 * a0 - x1 * a1 + x2 * a2 - x3 * a3)
    (hw2 : w2 = x0 * a0 - x1 * a1 - x2 * a2 + x3 * a3) :
    w0 ^ 2 + w1 ^ 2 + w2 ^ 2 ≤
      28 / 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
  have e1 : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = x0 * (a0 * (w0 + w1 + w2)) + x1 * (a1 * (w0 - w1 - w2))
      + x2 * (a2 * (-w0 + w1 - w2)) + x3 * (a3 * (-w0 - w1 + w2)) := by
    linear_combination w0 * hw0 + w1 * hw1 + w2 * hw2
  have h1 := cs4 x0 x1 x2 x3 (a0 * (w0 + w1 + w2)) (a1 * (w0 - w1 - w2))
    (a2 * (-w0 + w1 - w2)) (a3 * (-w0 - w1 + w2))
  rw [← e1] at h1
  have h2 := cs4 (a0 ^ 2) (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) ((w0 + w1 + w2) ^ 2) ((w0 - w1 - w2) ^ 2)
    ((-w0 + w1 - w2) ^ 2) ((-w0 - w1 + w2) ^ 2)
  have h3 := quartic v0 v1 v2
  rw [← ha0, ← ha1, ← ha2, ← ha3] at h3
  have h4 := quartic w0 w1 w2
  refine chain _ _ _ ((a0 * (w0 + w1 + w2)) ^ 2 + (a1 * (w0 - w1 - w2)) ^ 2 +
    (a2 * (-w0 + w1 - w2)) ^ 2 + (a3 * (-w0 - w1 + w2)) ^ 2) (a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + a3 ^ 4)
    ((w0 + w1 + w2) ^ 4 + (w0 - w1 - w2) ^ 4 + (-w0 + w1 - w2) ^ 4 + (-w0 - w1 + w2) ^ 4)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) h1 ?_ h3 h4
  have e2 : ∀ s t : ℝ, (s * t) ^ 2 = s ^ 2 * t ^ 2 := fun s t => by ring
  have e3 : ∀ s : ℝ, (s ^ 2) ^ 2 = s ^ 4 := fun s => by ring
  simpa only [e2, e3] using h2

lemma T_sq_le (y : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖T y v‖ ^ 2 ≤ 28 / 3 * ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h := core (y 0) (y 1) (y 2) (y 3) (v 0) (v 1) (v 2) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  simp only [T, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, A, u, Matrix.of_apply,
    Real.norm_eq_abs, sq_abs, smul_eq_mul]
  simp
  linarith [h]

lemma T_le (y : EuclideanSpace ℝ (Fin 4)) : ‖T y‖ ≤ 28 / Real.sqrt 84 * ‖y‖ := by
  have hs : (0 : ℝ) < Real.sqrt 84 := by positivity
  have hs2 : Real.sqrt 84 ^ 2 = 84 := Real.sq_sqrt (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have e : (28 / Real.sqrt 84 * ‖y‖ * ‖v‖) ^ 2 = 28 / 3 * ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    field_simp
    rw [hs2]; ring
  rw [e]
  exact T_sq_le y v

lemma norm_p (j : Fin 4) : ‖p j‖ = Real.sqrt 84 := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  fin_cases j <;> simp [p, Fin.sum_univ_four] <;> norm_num

lemma T_p (j : Fin 4) : T (p j) (uE j) = (28 : ℝ) • uE j := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [T, p, uE, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.mulVec, dotProduct, A, u] <;> norm_num

lemma uE_ne (j : Fin 4) : uE j ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  fin_cases j <;> simp [uE, u] at h0

lemma T_p_ge (j : Fin 4) : 28 ≤ ‖T (p j)‖ := by
  have h := (T (p j)).le_opNorm (uE j)
  rw [T_p, norm_smul] at h
  have hpos : 0 < ‖uE j‖ := norm_pos_iff.mpr (uE_ne j)
  have : ‖(28 : ℝ)‖ = 28 := by norm_num
  rw [this] at h
  exact le_of_mul_le_mul_right h hpos

lemma ratio_eq (y : EuclideanSpace ℝ (Fin 4)) : ratio A y = ‖T y‖ / ‖y‖ := by
  simp [ratio, T]

lemma ratio_le (y : EuclideanSpace ℝ (Fin 4)) : ratio A y ≤ 28 / Real.sqrt 84 := by
  rw [ratio_eq]
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ hpos]; exact T_le y

lemma ratio_p (j : Fin 4) : 28 / Real.sqrt 84 ≤ ratio A (p j) := by
  rw [ratio_eq, norm_p]
  exact div_le_div_of_nonneg_right (T_p_ge j) (Real.sqrt_nonneg _)

lemma p_ne (j : Fin 4) : p j ≠ 0 := by
  intro h
  have := norm_p j
  rw [h, norm_zero] at this
  have hs : (0 : ℝ) < Real.sqrt 84 := by positivity
  linarith

lemma p_apply (j k : Fin 4) : p j k = if k = j then (9 : ℝ) else 1 := rfl

lemma p_prop (i j : Fin 4) (c : ℝ) (h : p j = c • p i) : i = j := by
  by_contra hne
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z j) h
  simp only [PiLp.smul_apply, p_apply, smul_eq_mul, if_true, if_neg hne,
    if_neg (Ne.symm hne)] at h1 h2
  linarith

lemma p_inj : Function.Injective p := by
  intro i j h
  exact p_prop i j 1 (by rw [one_smul, h])

end OMA.P_mo_448003

open OMA.S_mo_448003 OMA.P_mo_448003 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) := by
  intro hmain
  have h := hmain ℝ 3 4 A
    (by
      intro i
      ext a b
      simp [A, Matrix.conjTranspose_apply, mul_comm])
    (Set.range p)
    (by
      rintro x ⟨j, rfl⟩
      refine ⟨p_ne j, Filter.Eventually.of_forall fun y => ?_⟩
      exact (ratio_le y).trans (ratio_p j))
    (by
      rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ ⟨c, hc⟩
      rw [p_prop i j c hc])
  rw [← Set.image_univ, p_inj.encard_image, Set.encard_univ] at h
  simp at h
  exact absurd h (by decide)
