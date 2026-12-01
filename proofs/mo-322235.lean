import OMAStatements.S_mo_322235

open Finset

namespace OMA_mo_322235

private theorem multichoose_step (t : ℝ) (n : ℕ) :
    (↑(n + 1) : ℝ) * Ring.multichoose t (n + 1) = (t + n) * Ring.multichoose t n := by
  have h (j : ℕ) : (j.factorial : ℝ) * Ring.multichoose t j =
      (ascPochhammer ℝ j).eval t := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  calc
    (n.factorial : ℝ) * (↑(n + 1) * Ring.multichoose t (n + 1)) =
        ((n + 1).factorial : ℝ) * Ring.multichoose t (n + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
    _ = (ascPochhammer ℝ n).eval t * (t + n) := by rw [h, ascPochhammer_succ_eval]
    _ = (n.factorial : ℝ) * ((t + n) * Ring.multichoose t n) := by
      rw [← h]
      ring

private noncomputable def derivativeSum (t : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, Ring.multichoose t j / ((n : ℝ) - j)

-- The difference between the two weighted sums telescopes.
private theorem derivativeSum_step (t : ℝ) (n : ℕ) :
    (↑(n + 1) : ℝ) * derivativeSum t (n + 1) =
      Ring.multichoose t n + (t + n) * derivativeSum t n := by
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  have term (j : ℕ) (hj : j ∈ range n) :
      (↑(n + 1) : ℝ) * (Ring.multichoose t (j + 1) / (↑(n + 1) - ↑(j + 1))) -
        (t + n) * (Ring.multichoose t j / ((n : ℝ) - j)) =
      Ring.multichoose t (j + 1) - Ring.multichoose t j := by
    have hj' : (j : ℝ) < n := by exact_mod_cast (mem_range.mp hj)
    rw [show (↑(n + 1) : ℝ) - ↑(j + 1) = (n : ℝ) - j by
      push_cast
      ring]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff (sub_ne_zero.mpr hj'.ne')).2
    have hstep := multichoose_step t j
    push_cast at hstep ⊢
    linear_combination hstep
  apply sub_eq_iff_eq_add.mp
  unfold derivativeSum
  rw [sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
  have hzero : (↑(n + 1) : ℝ) * (Ring.multichoose t 0 / (↑(n + 1) - ↑(0 : ℕ))) =
      Ring.multichoose t 0 := by
    simp only [Nat.cast_zero, sub_zero]
    field_simp
  rw [hzero, add_comm _ (Ring.multichoose t 0), add_sub_assoc, ← sum_sub_distrib]
  rw [sum_congr rfl term, sum_range_sub]
  ring

private theorem hasDerivAt_multichoose (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Ring.multichoose y n) (derivativeSum t n) t := by
  induction n with
  | zero =>
      simpa [derivativeSum] using (hasDerivAt_const t (1 : ℝ))
  | succ n ih =>
      have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
      have hlinear : HasDerivAt (fun y : ℝ => y + n) 1 t :=
        (hasDerivAt_id t).add_const (n : ℝ)
      have hd := (hlinear.mul ih).div_const (↑(n + 1) : ℝ)
      have hfun : (fun y : ℝ => (y + n) * Ring.multichoose y n / ↑(n + 1)) =
          (fun y : ℝ => Ring.multichoose y (n + 1)) := by
        funext y
        exact (div_eq_iff hn).2 (by rw [mul_comm _ (↑(n + 1) : ℝ), multichoose_step])
      change HasDerivAt (fun y : ℝ => (y + n) * Ring.multichoose y n / ↑(n + 1)) _ t at hd
      rw [hfun] at hd
      convert hd using 1
      rw [eq_div_iff hn, mul_comm _ (↑(n + 1) : ℝ), derivativeSum_step, one_mul, add_comm]

private theorem derivativeSum_eq (k : ℕ) (x : ℝ) :
    derivativeSum (x - k + 1) k =
      ∑ i ∈ Icc 1 k, (1 / (i : ℝ)) * Ring.choose (x - (i : ℝ)) (k - i) := by
  unfold derivativeSum
  refine sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    have := mem_range.mp ha
    have := mem_range.mp hb
    omega
  · intro i hi
    have := mem_Icc.mp hi
    exact ⟨k - i, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjk : j ≤ k := Nat.le_of_lt (mem_range.mp hj)
    rw [Nat.sub_sub_self hjk, Nat.cast_sub hjk, Ring.choose]
    rw [show x - ((k : ℝ) - j) - j + 1 = x - k + 1 by ring]
    ring

end OMA_mo_322235

open OMA_mo_322235 in
theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  have hshift : HasDerivAt (fun y : ℝ => y - k + 1) 1 x :=
    ((hasDerivAt_id x).sub_const (k : ℝ)).add_const 1
  have hd := (hasDerivAt_multichoose k (x - k + 1)).comp x hshift
  rw [mul_one] at hd
  change HasDerivAt (fun y : ℝ => Ring.choose y k) _ x at hd
  rw [hd.deriv, derivativeSum_eq]
