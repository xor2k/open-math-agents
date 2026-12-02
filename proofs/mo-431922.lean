import OMAStatements.S_mo_431922
import Mathlib

namespace MO431922H
open OMA.S_mo_431922 Set MeasureTheory Filter
open scoped Topology

lemma mean_even (g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x) : mean g = 0 := by
  unfold mean
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) (fun x => x * g x)
  simp only [neg_neg, hg] at h
  have : (∫ x in (-1:ℝ)..1, -x * g x) = - ∫ x in (-1:ℝ)..1, x * g x := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  linarith

lemma step_even (β : ℝ) (g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x) : ∀ x, step β g (-x) = step β g x := by
  intro x
  simp only [step, mean_even g hg, mul_zero, zero_sub, neg_neg, hg]
  rw [min_comm, max_comm]

lemma supp (β : ℝ) (g : ℝ → ℝ) (x : ℝ) (hx : g x = 0) : ∀ n : ℕ, (step β)^[n] g x = 0 := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; simp [step, ih]

noncomputable def f0 : ℝ → ℝ := fun x => 8 * max 0 (-(x + 1/2))

lemma f0_density : Density f0 := by
  refine ⟨fun x _ => by unfold f0; positivity, ?_, ?_⟩
  · exact (by unfold f0; fun_prop : Continuous f0).intervalIntegrable _ _
  · have hc : Continuous f0 := by unfold f0; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -1/2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : (∫ x in (-1:ℝ)..(-1/2), f0 x) = ∫ x in (-1:ℝ)..(-1/2), (-8 * x - 4) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp only [f0]; rw [max_eq_right (by linarith [hx.2])]; ring
    have h2 : (∫ x in (-1/2:ℝ)..1, f0 x) = ∫ x in (-1/2:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp only [f0]; rw [max_eq_left (by linarith [hx.1])]; ring
    rw [h1, h2, intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x : ℝ => -8 * x)).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp
    norm_num

lemma hz (β : ℝ) : ∀ n : ℕ, (∫ x in (-1:ℝ)..1, max 0 (x + 1/2) * (OMA.S_mo_431922.step β)^[n] f0 x) = 0 := by
    intro n
    have e : (fun x : ℝ => max 0 (x + 1/2) * (OMA.S_mo_431922.step β)^[n] f0 x) = fun _ => 0 := by
      ext x
      by_cases hx : x ≤ -1/2
      · rw [max_eq_left (by linarith)]; ring
      · rw [supp _ _ x (by simp only [f0]; rw [max_eq_left (by linarith)]; ring) n]; ring
    rw [e]; simp

end MO431922H

open MO431922H in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  intro h
  have hu : OMA.S_mo_431922.Density (fun _ => (1/2 : ℝ)) := by
    refine ⟨fun _ _ => by norm_num, intervalIntegrable_const, ?_⟩
    simp; norm_num
  have hev : ∀ x : ℝ, (fun _ => (1/2:ℝ)) (-x) = (fun _ => (1/2:ℝ)) x := fun _ => rfl
  rcases h with h | h | h | h
  · have := h (1/2) (by norm_num) (by norm_num) _ hu
    rw [mean_even _ (step_even _ _ hev), mean_even _ hev] at this
    exact lt_irrefl _ this
  · have := h 2 (by norm_num) _ hu
    rw [mean_even _ (step_even _ _ hev), mean_even _ hev] at this
    exact lt_irrefl _ this
  all_goals
    first
    | have := h (1/2) (by norm_num) (by norm_num) f0 f0_density (fun x => max 0 (x + 1/2)) (by fun_prop)
    | have := h 2 (by norm_num) f0 f0_density (fun x => max 0 (x + 1/2)) (by fun_prop)
    simp only [hz] at this
    have := tendsto_nhds_unique tendsto_const_nhds this
    norm_num at this
