import OMAStatements.S_mo_147288

open OMA.S_mo_147288
open MeasureTheory
open scoped BigOperators

namespace DiskFourierProof

lemma cis_norm (u : ℝ) : ‖cis u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I u

lemma cis_sub_one_le (u : ℝ) : ‖cis u - 1‖ ≤ ‖u‖ := by
  have hre : (cis u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
  have hunit := Complex.sq_norm_sub_sq_re (cis u)
  rw [cis_norm, hre] at hunit
  have hdiff := Complex.sq_norm_sub_sq_re (cis u - 1)
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, hre] at hdiff
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith only [hdiff, hunit, Real.one_sub_sq_div_two_le_cos (x := u)]

lemma cis_sub_le (u v : ℝ) : ‖cis u - cis v‖ ≤ ‖u - v‖ := by
  have hshift : cis u = cis v * cis (u - v) := by
    unfold cis
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    rw [Complex.ofReal_sub]
    ring
  calc
    ‖cis u - cis v‖ = ‖cis v * (cis (u - v) - 1)‖ := by
      rw [hshift, mul_sub, mul_one]
    _ = ‖cis (u - v) - 1‖ := by rw [Complex.norm_mul, cis_norm, one_mul]
    _ ≤ ‖u - v‖ := cis_sub_one_le (u - v)

lemma wave_norm (k x : Point) : ‖wave k x‖ = 1 :=
  cis_norm _

lemma wave_sub_le (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x - y‖ := by
  have hpi : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  calc
    ‖wave k x - wave k y‖ ≤
        ‖2 * Real.pi * inner ℝ k x - 2 * Real.pi * inner ℝ k y‖ :=
      cis_sub_le _ _
    _ = 2 * Real.pi * ‖inner ℝ k (x - y)‖ := by
      rw [← mul_sub, ← inner_sub_right, norm_mul, Real.norm_of_nonneg hpi]
    _ ≤ 2 * Real.pi * (‖k‖ * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) k (x - y)) hpi
    _ = 2 * Real.pi * ‖k‖ * ‖x - y‖ := (mul_assoc _ _ _).symm

lemma sample_error (k x y : Point) (a b : ℂ) (r e : ℝ)
    (hr : ‖x - y‖ ≤ r) (he : ‖a - b‖ ≤ e) :
    ‖a * wave k x - b * wave k y‖ ≤ e + ‖b‖ * (2 * Real.pi * ‖k‖ * r) := by
  have hfactor : 0 ≤ 2 * Real.pi * ‖k‖ :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (norm_nonneg k)
  have hw : ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * r :=
    (wave_sub_le k x y).trans (mul_le_mul_of_nonneg_left hr hfactor)
  calc
    ‖a * wave k x - b * wave k y‖ =
        ‖(a - b) * wave k x + b * (wave k x - wave k y)‖ := by
      congr 1
      ring
    _ ≤ ‖(a - b) * wave k x‖ + ‖b * (wave k x - wave k y)‖ :=
      norm_add_le _ _
    _ = ‖a - b‖ + ‖b‖ * ‖wave k x - wave k y‖ := by
      simp only [Complex.norm_mul, wave_norm, mul_one]
    _ ≤ e + ‖b‖ * (2 * Real.pi * ‖k‖ * r) :=
      add_le_add he (mul_le_mul_of_nonneg_left hw (norm_nonneg b))

end DiskFourierProof

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  classical
  intro n cells finiteCells nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have hfield : field f k = ∑ i, (∫ x, f x * wave k x ∂(cells i)) := by
    rw [field, hcover]
    first
    | exact integral_finsetSum_measure (fun i _ => hint i)
    | exact integral_finset_sum_measure (fun i _ => hint i)
  have hcell (i : Fin n) :
      ‖(∫ x, f x * wave k x ∂(cells i)) -
        (cells i).real Set.univ • (samples i * wave k (nodes i))‖ ≤
          (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
            (cells i).real Set.univ := by
    letI : IsFiniteMeasure (cells i) := finiteCells i
    have hconst : Integrable (fun _ : Point => samples i * wave k (nodes i)) (cells i) :=
      integrable_const _
    have hpointwise : ∀ᵐ x ∂(cells i),
        ‖f x * wave k x - samples i * wave k (nodes i)‖ ≤
          err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i) := by
      filter_upwards [hdata i] with x hx
      exact DiskFourierProof.sample_error k x (nodes i) (f x) (samples i)
        (radius i) (err i) hx.1 hx.2
    have hbound := norm_integral_le_of_norm_le_const
      (μ := cells i) (f := fun x => f x * wave k x - samples i * wave k (nodes i))
      hpointwise
    simpa only [integral_sub (hint i) hconst, integral_const] using hbound
  have hquad : ‖field f k - rule cells nodes samples k‖ ≤
      ∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real Set.univ := by
    rw [hfield, rule, ← Finset.sum_sub_distrib]
    refine (norm_sum_le Finset.univ _).trans ?_
    exact Finset.sum_le_sum (fun i _ => hcell i)
  calc
    ‖field f k - value‖ =
        ‖(field f k - rule cells nodes samples k) +
          (rule cells nodes samples k - value)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖field f k - rule cells nodes samples k‖ + ‖rule cells nodes samples k - value‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add hquad hcompute
