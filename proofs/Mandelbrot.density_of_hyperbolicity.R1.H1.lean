import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1
import Mathlib

/-!
# Proof of `OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H1`

Proves the reduction of `Mandelbrot.density_of_hyperbolicity` to upper-half-plane parameters
within the escape disk `‖c‖ ≤ 2` outside both the main cardioid and the period-2 bulb.
-/

namespace OMA.MandelbrotR1

open Mandelbrot Metric

private lemma differentiable_iterate_quad (c : ℂ) (k : ℕ) :
    Differentiable ℂ (fun w ↦ w ^ 2 + c)^[k] := by
  induction k with
  | zero => simp [differentiable_id]
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (by fun_prop : Differentiable ℂ (fun w ↦ w ^ 2 + c)).comp ih

private lemma iterate_star (c z : ℂ) (k : ℕ) :
    (fun w ↦ w ^ 2 + starRingEnd ℂ c)^[k] (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun w ↦ w ^ 2 + c)^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp

private lemma deriv_quad (c z : ℂ) : deriv (fun w : ℂ ↦ w ^ 2 + c) z = 2 * z := by
  have h : HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * z ^ (2 - 1)) z :=
    (hasDerivAt_pow 2 z).add_const c
  simp [h.deriv]

private lemma deriv_iterate_star (c z : ℂ) (k : ℕ) :
    deriv (fun w ↦ w ^ 2 + starRingEnd ℂ c)^[k] (starRingEnd ℂ z) =
      starRingEnd ℂ (deriv (fun w ↦ w ^ 2 + c)^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.iterate_succ']
    have h1 : DifferentiableAt ℂ (fun w ↦ w ^ 2 + starRingEnd ℂ c)
        ((fun w ↦ w ^ 2 + starRingEnd ℂ c)^[k] (starRingEnd ℂ z)) := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w ↦ w ^ 2 + starRingEnd ℂ c)^[k] (starRingEnd ℂ z) :=
      (differentiable_iterate_quad (starRingEnd ℂ c) k) (starRingEnd ℂ z)
    have h3 : DifferentiableAt ℂ (fun w ↦ w ^ 2 + c) ((fun w ↦ w ^ 2 + c)^[k] z) := by fun_prop
    have h4 : DifferentiableAt ℂ (fun w ↦ w ^ 2 + c)^[k] z :=
      (differentiable_iterate_quad c k) z
    rw [deriv_comp (starRingEnd ℂ z) h1 h2, deriv_comp z h3 h4, iterate_star, ih,
      deriv_quad, deriv_quad]
    simp [map_ofNat]

lemma isAttractingCycle_star {c z : ℂ} {m : ℕ}
    (h : IsAttractingCycle (fun w ↦ w ^ 2 + c) m z) :
    IsAttractingCycle (fun w ↦ w ^ 2 + starRingEnd ℂ c) m (starRingEnd ℂ z) := by
  rcases h with ⟨hm, hper, _, hnorm⟩
  refine ⟨hm, ?_, (differentiable_iterate_quad (starRingEnd ℂ c) m) (starRingEnd ℂ z), ?_⟩
  · dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at hper ⊢
    rw [iterate_star, hper]
  · rwa [deriv_iterate_star, Complex.norm_conj]

lemma mandelbrotSet_star {c : ℂ} (hc : c ∈ mandelbrotSet) :
    starRingEnd ℂ c ∈ mandelbrotSet := by
  rw [mandelbrotSet_eq] at hc ⊢
  intro k
  have h0 : (0 : ℂ) = starRingEnd ℂ (0 : ℂ) := by simp
  rw [h0, iterate_star, Complex.norm_conj]
  exact hc k

private lemma isAttractingCycle_cardioid {c μ : ℂ} (hμ : ‖μ‖ < 1)
    (hc : c = μ / 2 - μ ^ 2 / 4) :
    IsAttractingCycle (fun w ↦ w ^ 2 + c) 1 (μ / 2) := by
  refine ⟨by decide, ?_, by fun_prop, ?_⟩
  · dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
    simp only [hc]
    ring
  · simp only [Function.iterate_one, deriv_quad]
    have h2 : 2 * (μ / 2) = μ := by ring
    rwa [h2]

private lemma isAttractingCycle_bulb {c : ℂ} (hc : ‖c + 1‖ < 1 / 4) :
    ∃ z, IsAttractingCycle (fun w ↦ w ^ 2 + c) 2 z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (-(4 * c + 3))
  let z : ℂ := (w - 1) / 2
  have hquad : z ^ 2 + z + c + 1 = 0 := by
    dsimp [z]
    linear_combination -hw / 4
  refine ⟨z, by decide, ?_, (differentiable_iterate_quad c 2) z, ?_⟩
  · dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
    linear_combination (z ^ 2 - z + c) * hquad
  · rw [Function.iterate_succ', deriv_comp z (by fun_prop) (by fun_prop),
      Function.iterate_one, deriv_quad, deriv_quad]
    have hd : 2 * (z ^ 2 + c) * (2 * z) = 4 * (c + 1) := by
      linear_combination 4 * (z - 1) * hquad
    rw [hd, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith

lemma exists_attracting_near_upper
    (h_hyp : ∀ c : ℂ, c ∈ mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
      (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
      ¬ (‖c + 1‖ < 1 / 4) →
      ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
        ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z)
    {c : ℂ} (hc : c ∈ mandelbrotSet) (him : 0 ≤ c.im) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℂ, ‖c' - c‖ < ε ∧ ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z := by
  have hc2 : ‖c‖ ≤ 2 := by
    rw [mandelbrotSet_eq] at hc
    simpa using hc 1
  by_cases hcard : ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4
  · obtain ⟨μ, hμ, rfl⟩ := hcard
    exact ⟨_, by simpa using hε, 1, μ / 2, isAttractingCycle_cardioid hμ rfl⟩
  · by_cases hbulb : ‖c + 1‖ < 1 / 4
    · obtain ⟨z, hz⟩ := isAttractingCycle_bulb hbulb
      exact ⟨c, by simpa using hε, 2, z, hz⟩
    · push Not at hcard
      exact h_hyp c hc him hc2 hcard hbulb ε hε

end OMA.MandelbrotR1

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H1 := by
  intro h_hyp c hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases him : 0 ≤ c.im
  · obtain ⟨c', hc', m, z, hz⟩ :=
      OMA.MandelbrotR1.exists_attracting_near_upper h_hyp hc him hε
    exact ⟨c', ⟨m, z, hz⟩, by simpa [dist_eq_norm, norm_sub_rev] using hc'⟩
  · have him' : 0 ≤ (starRingEnd ℂ c).im := by
      simp only [Complex.conj_im, Left.nonneg_neg_iff]
      exact le_of_not_ge him
    obtain ⟨c', hc', m, z, hz⟩ := OMA.MandelbrotR1.exists_attracting_near_upper
      h_hyp (OMA.MandelbrotR1.mandelbrotSet_star hc) him' hε
    refine ⟨starRingEnd ℂ c', ⟨m, starRingEnd ℂ z, OMA.MandelbrotR1.isAttractingCycle_star hz⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hst : starRingEnd ℂ c' - c = starRingEnd ℂ (c' - starRingEnd ℂ c) := by simp
    rw [hst, Complex.norm_conj]
    exact hc'
