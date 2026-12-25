import OMAStatements.S_mo_219293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219293.main := by
  intro N h a b
  have htri : ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ≤
      ∑ n ∈ Finset.range N, ‖a n‖ * ‖b (n + h)‖ := by
    calc ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖
        ≤ ∑ n ∈ Finset.range N, ‖a n * star (b (n + h))‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖a n‖ * ‖b (n + h)‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ by simp
  have hcs : ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2 ≤
      (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2) := by
    calc ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2
        ≤ (∑ n ∈ Finset.range N, ‖a n‖ * ‖b (n + h)‖) ^ 2 := by
          nlinarith [norm_nonneg (∑ n ∈ Finset.range N, a n * star (b (n + h)))]
      _ ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n ↦ ‖a n‖) (fun n ↦ ‖b (n + h)‖)
  have hsubA : ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤ ∑ n ∈ Finset.range (N + h), ‖a n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right N h))
      fun _ _ _ ↦ sq_nonneg _
  have hsubB : ∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2 ≤ ∑ n ∈ Finset.range (N + h), ‖b n‖ ^ 2 := by
    have hmap : ∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2 =
        ∑ m ∈ (Finset.range N).image (· + h), ‖b m‖ ^ 2 := by
      symm
      exact Finset.sum_image fun x _ y _ hxy ↦ Nat.add_right_cancel hxy
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega)
  have ham : ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ≤
      (1 / 2 : ℝ) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) + (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2)) := by
    calc ‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖
        ≤ ∑ n ∈ Finset.range N, ‖a n‖ * ‖b (n + h)‖ := htri
      _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) * (‖a n‖ ^ 2 + ‖b (n + h)‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg (‖a n‖ - ‖b (n + h)‖)]
      _ = (1 / 2 : ℝ) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) + (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hdiag : (∑ n ∈ Finset.range N, a n * star (a n)) =
      ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  refine ⟨hcs, hcs.trans (mul_le_mul hsubA hsubB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), ham, ?_, ?_, ?_⟩
  · rw [hdiag, Complex.ofReal_im]
  · rw [hdiag, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [hdiag, Complex.ofReal_re,
      Finset.sum_eq_zero_iff_of_nonneg (s := Finset.range N) (fun n _ ↦ sq_nonneg ‖a n‖)]
    simp [Finset.mem_range]
