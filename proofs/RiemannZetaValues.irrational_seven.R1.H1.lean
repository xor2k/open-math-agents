import OMAReductions.R_RiemannZetaValues_irrational_seven_R1
import Mathlib

/-! Small nonzero linear forms in the odd-index series at (7) imply the irrationality of `ζ(7)`. -/

/-- Clearing a rational denominator makes each nonzero linear form a nonzero integer. -/
private theorem irrational_of_small_linear_forms (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (p : ℤ) (q : ℕ),
      0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ε) :
    Irrational x := by
  by_contra hx
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hx
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  obtain ⟨p, q, hpos, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  let k : ℤ := (q : ℤ) * r.num - p * r.den
  have hk : (k : ℝ) = ((q : ℝ) * x - (p : ℝ)) * (r.den : ℝ) := by
    rw [hr, Rat.cast_def]
    push_cast [k]
    field_simp
  have hkabs : |(k : ℝ)| = |(q : ℝ) * x - (p : ℝ)| * (r.den : ℝ) := by
    rw [hk, abs_mul, abs_of_pos hd]
  have hsmall : |(k : ℝ)| < 1 := by
    rw [hkabs]
    exact (lt_div_iff₀ hd).mp hlt
  have hsmall' : |k| < 1 := by exact_mod_cast hsmall
  have hzero := Int.abs_lt_one_iff.mp hsmall'
  have hkpos : 0 < |(k : ℝ)| := by
    rw [hkabs]
    exact mul_pos hpos hd
  simp [hzero] at hkpos

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R1.H1 := by
  intro h
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 7
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have hζ : riemannZeta 7 = ((∑' n, f n : ℝ) : ℂ) := by
    simpa [f, Complex.ofReal_tsum] using
      (zeta_nat_eq_tsum_of_gt_one (k := 7) (by decide))
  have heven : Summable (fun n : ℕ => f (2 * n)) :=
    hf.comp_injective (by intro a b hab; omega)
  have hodd : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hf.comp_injective (by
      intro a b hab
      change 2 * a + 1 = 2 * b + 1 at hab
      omega)
  have hscale : (∑' n, f (2 * n)) = (∑' n, f n) / 128 := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_div]
    norm_num [mul_comm]
  have hlambda : (∑' n, f (2 * n + 1)) = ((127 / 128 : ℚ) : ℝ) * (∑' n, f n) := by
    have hsplit := tsum_even_add_odd heven hodd
    rw [hscale] at hsplit
    push_cast
    linarith
  have hirr : Irrational (∑' n, f (2 * n + 1)) := irrational_of_small_linear_forms _ h
  rw [hlambda, irrational_ratCast_mul_iff] at hirr
  exact ⟨_, hirr.2, hζ⟩
