import OMAStatements.S_mo_416091
import Mathlib.Tactic

open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_416091

open S_mo_416091

private def generator (g : ℤ) : Mat := !![0, 2; 2, (g : ℂ)]

private lemma norm_entry_le (A : Mat) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let col : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (A.col j)
  have hcol : ‖col‖ ≤ ‖A‖ := by
    simpa [col, EuclideanSpace.equiv, PiLp.ofLp_single, PiLp.norm_single,
      Matrix.mulVec_single_one] using
      A.l2_opNorm_mulVec (PiLp.single 2 j (1 : ℂ))
  exact (PiLp.norm_apply_le col i).trans hcol

private lemma sq_re_entry_le_trace (A : Mat) (i j : Fin 2) :
    (A i j).re ^ 2 ≤ (A * star A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  calc
    (A i j).re ^ 2 ≤ Complex.normSq (A i j) := by
      rw [Complex.normSq_apply]
      nlinarith only [sq_nonneg (A i j).im]
    _ ≤ ∑ c, Complex.normSq (A i c) :=
      Finset.single_le_sum (fun c _ ↦ Complex.normSq_nonneg (A i c)) (Finset.mem_univ j)
    _ ≤ ∑ r, ∑ c, Complex.normSq (A r c) :=
      Finset.single_le_sum
        (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ Complex.normSq_nonneg (A r c))
        (Finset.mem_univ i)

private lemma generator_mem_centralizer (g : ℤ) :
    generator g ∈ ({generator g, star (generator g)} : Set Mat).centralizer := by
  have hstar : star (generator g) = generator g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.star_apply]
  rw [hstar]
  simp [Set.mem_centralizer_iff]

private lemma commutation_entry {g : ℤ} {A : Mat} (hA : A ∈ generated (generator g)) :
    (g : ℝ) * (A 1 0).re = 2 * (A 1 1).re - 2 * (A 0 0).re := by
  have hcomm : generator g * A = A * generator g :=
    Set.mem_centralizer_iff.mp hA _ (generator_mem_centralizer g)
  have hentry := congrArg (fun M : Mat ↦ (M 1 0).re) hcomm
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, generator, Complex.add_re, Complex.mul_re]
    at hentry
  linarith only [hentry]

end OMA.P_mo_416091

open OMA.S_mo_416091 OMA.P_mo_416091 in
theorem OMA.solution : type_of% @OMA.S_mo_416091.main := by
  let m : Mat := !![0, 0; 2, 0]
  let n : Mat := !![1, 0; 0, 0]
  refine ⟨m, n, generator, ⟨0, zero_lt_one, ?_⟩, ?_⟩
  · intro g
    have hprod : generator g * n = m := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [generator, n, m, Matrix.mul_apply, Fin.sum_univ_two]
    simp [hprod, traceNorm]
  · rintro ⟨k', B, hk'⟩
    obtain ⟨g, hg⟩ := exists_int_gt (8 * B)
    obtain ⟨hgen, herr, hnorm⟩ := hk' g
    have hB : 0 ≤ B := (norm_nonneg (k' g)).trans hnorm
    have hg_pos : 0 ≤ (g : ℝ) := by linarith only [hg, hB]
    have hdiag₁ : (k' g 1 1).re ≤ B :=
      (Complex.re_le_norm _).trans ((norm_entry_le _ _ _).trans hnorm)
    have hdiag₀ : -B ≤ (k' g 0 0).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans
        ((norm_entry_le _ _ _).trans hnorm))).1
    have hoff : (k' g 1 0).re < 1 / 2 := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_left h hg_pos
      linarith only [hmul, commutation_entry hgen, hg, hdiag₁, hdiag₀]
    have htrace := (Real.sqrt_lt' zero_lt_one).mp herr
    have hentry := sq_re_entry_le_trace (m - k' g * n) 1 0
    have hres : ((m - k' g * n) 1 0).re = 2 - (k' g 1 0).re := by
      norm_num [m, n, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.sub_re]
    rw [hres] at hentry
    nlinarith only [htrace, hentry, hoff, sq_nonneg ((k' g 1 0).re - 1 / 2)]
