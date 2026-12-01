import OMAStatements.S_arxiv_2012_10759

open scoped BigOperators

namespace OMA.ArXiv201210759

open OMA.S_arxiv_2012_10759

private lemma sin_halfAngle_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) :
    0 < Real.sin (halfAngle n j) := by
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Ico.mp hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjlt : (j : ℝ) < n := by exact_mod_cast hjn
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos hjpos) hn
  · exact (div_lt_iff₀ hn).2 (mul_lt_mul_of_pos_left hjlt Real.pi_pos)

private lemma hasDerivAt_forceSummand (n k j : ℕ) (t : ℝ) (i : Fin 3)
    (hc : 0 < chord n j) :
    HasDerivAt (fun a => numerator n k j t a i /
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (if i = 2 then verticalDifference n k j t / chord n j ^ 3 else 0) 0 := by
  have hvertical : HasDerivAt (fun a => a * verticalDifference n k j t)
      (verticalDifference n k j t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (verticalDifference n k j t)
  have hradicand : HasDerivAt (fun a => chord n j ^ 2 +
      (a * verticalDifference n k j t) ^ 2) 0 0 := by
    simpa using (hvertical.fun_pow 2).const_add (chord n j ^ 2)
  have hradicand₀ : chord n j ^ 2 + (0 * verticalDifference n k j t) ^ 2 =
      chord n j ^ 2 := by simp
  have hsqrt₀ : Real.sqrt (chord n j ^ 2 + (0 * verticalDifference n k j t) ^ 2) =
      chord n j := by rw [hradicand₀, Real.sqrt_sq hc.le]
  have hdenominator : HasDerivAt (fun a =>
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3) 0 0 := by
    simpa using (hradicand.sqrt (by rw [hradicand₀]; exact pow_ne_zero 2 hc.ne')).fun_pow 3
  have hnumerator : HasDerivAt (fun a => numerator n k j t a i)
      (if i = 2 then verticalDifference n k j t else 0) 0 := by
    fin_cases i
    · simpa [numerator] using hasDerivAt_const (0 : ℝ) (1 - Real.cos (2 * halfAngle n j))
    · simpa [numerator] using hasDerivAt_const (0 : ℝ) (-Real.sin (2 * halfAngle n j))
    · simpa [numerator] using hvertical
  have hchord₃ := pow_ne_zero 3 hc.ne'
  refine (hnumerator.fun_div hdenominator ?_).congr_deriv ?_
  · simpa only [hsqrt₀] using hchord₃
  · simp only [hsqrt₀]
    simp only [mul_zero, sub_zero, sq]
    rw [mul_div_mul_right _ _ hchord₃]
    split <;> simp

private lemma sum_verticalDifference (n k : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3) =
      sk n k * Real.sin t := by
  let f (j : ℕ) := verticalDifference n k j t / chord n j ^ 3
  let w (j : ℕ) := Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3
  have hreflect : (∑ j ∈ Finset.Ico 1 n, f (n - j)) = ∑ j ∈ Finset.Ico 1 n, f j := by
    simpa using Finset.sum_Ico_reflect f 1 (m := n) (n := n) (Nat.le_succ n)
  have hpair : (∑ j ∈ Finset.Ico 1 n, (f j + f (n - j))) =
      ∑ j ∈ Finset.Ico 1 n, (1 / 2 * Real.sin t) * w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := (Finset.mem_Ico.mp hj).2
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hangle : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub hjn.le]
      field_simp [hn]
    have hdelay : t + delay n k (n - j) = (t - delay n k j) + k * (2 * Real.pi) := by
      unfold delay
      rw [hangle]
      ring
    have hsin := Real.sin_add_nat_mul_two_pi (t - delay n k j) k
    rw [← hdelay] at hsin
    dsimp only [f, w, verticalDifference, chord]
    rw [hangle, Real.sin_pi_sub, hsin, Real.sin_add, Real.sin_sub,
      show delay n k j = 2 * ((k : ℝ) * halfAngle n j) by unfold delay; ring,
      Real.cos_two_mul_eq_one_sub]
    field_simp [(sin_halfAngle_pos n j hj).ne']
    ring
  rw [Finset.sum_add_distrib, hreflect, ← Finset.mul_sum] at hpair
  change (∑ j ∈ Finset.Ico 1 n, f j) = (1 / 4) * (∑ j ∈ Finset.Ico 1 n, w j) * Real.sin t
  calc
    (∑ j ∈ Finset.Ico 1 n, f j) =
        (1 / 2) * ((∑ j ∈ Finset.Ico 1 n, f j) + ∑ j ∈ Finset.Ico 1 n, f j) := by ring
    _ = _ := by rw [hpair]; ring

end OMA.ArXiv201210759

open OMA.S_arxiv_2012_10759 OMA.ArXiv201210759 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i _
  unfold verticalForce
  refine (HasDerivAt.fun_sum (fun j hj => hasDerivAt_forceSummand n k j t i ?_)).congr_deriv ?_
  · exact mul_pos (by norm_num) (sin_halfAngle_pos n j hj)
  · by_cases hi : i = 2
    · simpa only [hi, if_true] using sum_verticalDifference n k t
    · simp [hi]
