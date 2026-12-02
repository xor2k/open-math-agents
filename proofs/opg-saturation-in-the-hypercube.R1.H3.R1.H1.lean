import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1
import Mathlib

/-! A sequence `a d / 2^d` of rationals whose dyadic differences are controlled by
`k * dist (2^(d₂-d₁) a d₁) (a d₂) ≤ 2^d₂` is Cauchy, hence convergent in `ℝ`. -/

open Filter
open scoped Topology

lemma cast_dist_eq (x y : ℕ) : ((Nat.dist x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
  unfold Nat.dist
  rcases le_total x y with h | h
  · have : x - y = 0 := Nat.sub_eq_zero_of_le h
    rw [this, Nat.cast_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by
      have : (x : ℝ) ≤ y := by exact_mod_cast h
      linarith)]
    simp
  · have : y - x = 0 := Nat.sub_eq_zero_of_le h
    rw [this, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by
      have : (y : ℝ) ≤ x := by exact_mod_cast h
      linarith)]
    simp

lemma cauchy_conv (a : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      k * Nat.dist (2 ^ (d₂ - d₁) * a d₁) (a d₂) ≤ 2 ^ d₂) :
    ∃ L : ℝ, Tendsto (fun d : ℕ => (a d : ℝ) / 2 ^ d) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨D, hD⟩ := h (k + 1) (by omega)
  refine ⟨D, fun n hn => ?_⟩
  have h1 := hD D n le_rfl hn
  have h2 : ((k + 1 : ℕ) : ℝ) * ((Nat.dist (2 ^ (n - D) * a D) (a n) : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast h1
  rw [cast_dist_eq] at h2
  push_cast at h2
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hpD : (0 : ℝ) < 2 ^ D := by positivity
  have e : (2 : ℝ) ^ n = 2 ^ (n - D) * 2 ^ D := by
    rw [← pow_add]; congr 1; omega
  rw [Real.dist_eq]
  have e2 : (a n : ℝ) / 2 ^ n - a D / 2 ^ D = ((a n : ℝ) - 2 ^ (n - D) * a D) / 2 ^ n := by
    rw [e]; field_simp
  rw [e2, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [abs_sub_comm] at h2
  have hk1 : (0:ℝ) < (k : ℝ) + 1 := by positivity
  have : 1 / ((k:ℝ) + 1) < ε := lt_of_le_of_lt (by gcongr) hk
  have h3 : |(a n : ℝ) - 2 ^ (n - D) * a D| ≤ 2 ^ n / ((k:ℝ) + 1) := by
    rw [le_div_iff₀ hk1]; linarith
  calc _ ≤ 2 ^ n / ((k:ℝ) + 1) := h3
    _ = 2 ^ n * (1 / ((k:ℝ) + 1)) := by ring
    _ < ε * 2 ^ n := by rw [mul_comm]; exact mul_lt_mul_of_pos_right this hp

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro h hs m hm
  exact cauchy_conv _ (fun k hk => h hs m k hm hk)
