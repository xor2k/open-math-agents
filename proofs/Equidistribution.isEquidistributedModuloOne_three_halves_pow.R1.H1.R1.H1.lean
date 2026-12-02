import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1
import Mathlib

open Filter
open scoped Topology

/-- A complex sum of unit exponentials splits into its cosine and sine sums. -/
lemma exp_sum_eq (h : ℕ) (N : ℕ) :
    (∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) =
    ((∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
    ((∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ)
      * Complex.I := by
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
      ((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem OMA.solution : OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  unfold OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1
  intro hyp h hh h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk1 : 1 ≤ k := by
    have : (0:ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  obtain ⟨N₀, hN⟩ := hyp h k hh h2 h3 hk1
  refine ⟨N₀ + 1, fun N hN1 => ?_⟩
  obtain ⟨hc, hs⟩ := hN N (by omega)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [dist_zero_right, norm_div, exp_sum_eq]
  set c := ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  set s := ∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  have hn : ‖(c : ℂ) + (s : ℂ) * Complex.I‖ ≤ |c| + |s| := by
    refine (norm_add_le _ _).trans ?_
    simp
  rw [Complex.norm_natCast, div_lt_iff₀ hNpos]
  have h2e : 2 / ε < k := hk
  rw [div_lt_iff₀ hε] at h2e
  have : (k:ℝ) * (|c| + |s|) ≤ 2 * N := by nlinarith
  nlinarith
