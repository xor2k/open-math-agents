import OMAStatements.S_mo_220222
import Mathlib

namespace OMA.P220222

open Filter Topology OMA.S_mo_220222

/-- For `x ≥ 1` the sum contains the term `n = 1`, equal to `1`, and all terms are
nonnegative, so it is at least `1`. -/
lemma one_le_S (x : ℝ) (hx : 1 ≤ x) : 1 ≤ S x := by
  unfold S
  have h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := by
    simp only [Finset.mem_Icc, le_refl, true_and]
    exact Nat.one_le_floor_iff x |>.mpr hx
  have := Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) * (Nat.totient n : ℝ)))
    (fun n _ => by positivity) h1
  simpa using this

/-- `C * (log x / x)` tends to `0`. -/
lemma tendsto_bound (C : ℝ) : Tendsto (fun x : ℝ => C * (Real.log x / x)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  simpa using h.const_mul C

end OMA.P220222

open Filter OMA.S_mo_220222 OMA.P220222 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220222.main) := by
  rintro ⟨C, x₀, h⟩
  have hev : ∀ᶠ x : ℝ in atTop, C * (Real.log x / x) < 1 :=
    (tendsto_bound C).eventually (gt_mem_nhds one_pos)
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    (hev.and ((eventually_ge_atTop x₀).and (eventually_ge_atTop 1))).exists
  have := h x hx2
  have := one_le_S x hx3
  linarith
