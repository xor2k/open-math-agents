import OMAStatements.S_mo_447876

open OMA.S_mo_447876

namespace OMA.Mo447876Proof

abbrev Index := ℤ × ℤ × ℤ × ℤ

def swapIndex : Equiv.Perm Index where
  toFun k := (k.1, k.2.2.1, k.2.1, k.2.2.2)
  invFun k := (k.1, k.2.2.1, k.2.1, k.2.2.2)
  left_inv := by
    rintro ⟨a, b, c, d⟩
    rfl
  right_inv := by
    rintro ⟨a, b, c, d⟩
    rfl

def reflectIndex : Equiv.Perm Index where
  toFun k := (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
  invFun k := (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
  left_inv := by
    rintro ⟨a, b, c, d⟩
    simp
  right_inv := by
    rintro ⟨a, b, c, d⟩
    simp

def translateIndex : Equiv.Perm Index where
  toFun k := (k.1, k.2.1, k.2.2.1 + k.1, k.2.2.2 + k.2.1)
  invFun k := (k.1, k.2.1, k.2.2.1 - k.1, k.2.2.2 - k.2.1)
  left_inv := by
    rintro ⟨a, b, c, d⟩
    simp
  right_inv := by
    rintro ⟨a, b, c, d⟩
    simp

def invertIndex : Equiv.Perm Index where
  toFun k := (k.2.2.1, k.2.2.2, -k.1, -k.2.1)
  invFun k := (-k.2.2.1, -k.2.2.2, k.1, k.2.1)
  left_inv := by
    rintro ⟨a, b, c, d⟩
    simp
  right_inv := by
    rintro ⟨a, b, c, d⟩
    simp

lemma theta_reindex {z τ w σ : ℂ} (e : Equiv.Perm Index)
    (h : ∀ k, summand z τ k = summand w σ (e k)) : theta z τ = theta w σ := by
  unfold theta
  calc
    (∑' k, summand z τ k) = (∑' k, summand w σ (e k)) := tsum_congr h
    _ = (∑' k, summand w σ k) := e.tsum_eq (summand w σ)

lemma normSq_pair (z u v : ℂ) :
    Complex.normSq (u * z + v) + Complex.normSq (u * (starRingEnd ℂ) z + v) =
      2 * (Complex.normSq z * Complex.normSq u +
        2 * z.re * (u.re * v.re + u.im * v.im) + Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma neg_coefficients (τ : ℂ) (a b : ℤ) :
    ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) = -((a : ℂ) * τ + (b : ℂ)) := by
  simp only [Int.cast_neg]
  ring

lemma theta_swap (z τ : ℂ) : theta z τ = theta τ z := by
  refine theta_reindex swapIndex ?_
  rintro ⟨a, b, c, d⟩
  unfold summand
  apply congrArg (fun r : ℝ => Real.exp (-2 * Real.pi * r))
  rw [mul_comm z.im τ.im]
  apply congrArg (fun r : ℝ => r / (τ.im * z.im))
  simp only [swapIndex, Equiv.coe_fn_mk, normSq_pair]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
    zero_add, add_zero]
  ring

lemma theta_reflect (z τ : ℂ) : theta (-(starRingEnd ℂ) z) τ = theta z τ := by
  refine theta_reindex reflectIndex ?_
  rintro ⟨a, b, c, d⟩
  unfold summand
  apply congrArg (fun r : ℝ => Real.exp (-2 * Real.pi * r))
  simp only [reflectIndex, Equiv.coe_fn_mk, neg_coefficients, normSq_pair,
    Complex.normSq_neg, Complex.normSq_conj, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, neg_neg]
  ring

lemma theta_translate (z τ : ℂ) : theta (z + 1) τ = theta z τ := by
  refine theta_reindex translateIndex ?_
  rintro ⟨a, b, c, d⟩
  unfold summand
  apply congrArg (fun r : ℝ => Real.exp (-2 * Real.pi * r))
  simp only [translateIndex, Equiv.coe_fn_mk, normSq_pair]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.intCast_re,
    Complex.intCast_im, Int.cast_add, zero_mul, sub_zero, zero_add, add_zero]
  ring

lemma theta_invert (z τ : ℂ) (hz : 0 < z.im) (hτ : 0 < τ.im) :
    theta (-z⁻¹) τ = theta z τ := by
  have hz0 : z ≠ 0 := by
    intro h
    have hi : z.im = 0 := by
      simpa only [Complex.zero_im] using congrArg Complex.im h
    exact (ne_of_gt hz) hi
  have hn : Complex.normSq z ≠ 0 :=
    fun h => hz0 (Complex.normSq_eq_zero.mp h)
  refine theta_reindex invertIndex ?_
  rintro ⟨a, b, c, d⟩
  unfold summand
  apply congrArg (fun r : ℝ => Real.exp (-2 * Real.pi * r))
  simp only [invertIndex, Equiv.coe_fn_mk, neg_coefficients, normSq_pair,
    Complex.normSq_neg, Complex.normSq_inv, Complex.neg_re, Complex.neg_im,
    Complex.inv_re, Complex.inv_im, neg_div, neg_neg]
  field_simp [hn, ne_of_gt hz, ne_of_gt hτ] <;> ring

end OMA.Mo447876Proof

open OMA.Mo447876Proof

theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  intro z τ hz hτ
  refine ⟨theta_swap z τ, theta_reflect z τ, ?_, theta_translate z τ, ?_,
    theta_invert z τ hz hτ, ?_⟩
  · calc
      theta z (-(starRingEnd ℂ) τ) = theta (-(starRingEnd ℂ) τ) z := theta_swap _ _
      _ = theta τ z := theta_reflect τ z
      _ = theta z τ := theta_swap τ z
  · calc
      theta z (τ + 1) = theta (τ + 1) z := theta_swap _ _
      _ = theta τ z := theta_translate τ z
      _ = theta z τ := theta_swap τ z
  · calc
      theta z (-τ⁻¹) = theta (-τ⁻¹) z := theta_swap _ _
      _ = theta τ z := theta_invert τ z hτ hz
      _ = theta z τ := theta_swap τ z
