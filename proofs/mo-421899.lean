import OMAStatements.S_mo_421899
import Mathlib

namespace MO421899H
open MeasureTheory

lemma key {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖s • w + ι y‖ := by
  have h0 : inner ℝ (s • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι, mul_zero]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [LinearIsometry.norm_map] at this
  have hp : 0 ≤ ‖s • w‖ * ‖s • w‖ := by positivity
  nlinarith [norm_nonneg y, norm_nonneg (s • w + ι y)]

lemma decay {n : ℕ} (A : ℝ) (k : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hu : ∀ x, (1 + ‖x‖) ^ k * ‖u x‖ ≤ A) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin n)) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖u x‖ ≤ A * (1 + ‖y‖) ^ (-(k : ℝ)) := by
  have h1 : (0:ℝ) < (1 + ‖y‖) ^ k := by positivity
  have h2 : (1 + ‖y‖) ^ k ≤ (1 + ‖x‖) ^ k := by gcongr
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  calc ‖u x‖ * (1 + ‖y‖) ^ k ≤ (1 + ‖x‖) ^ k * ‖u x‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ A := hu x

end MO421899H

open MO421899H MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  set A : ℝ := 2 ^ (n + 1) * ((Finset.Iic ((n + 1, 1) : ℕ × ℕ)).sup
    fun m => SchwartzMap.seminorm ℝ m.1 m.2) f with hA
  have h0 : ∀ x, (1 + ‖x‖) ^ (n + 1) * ‖f x‖ ≤ A := by
    intro x
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1) (n := 0)
      le_rfl (Nat.zero_le _) f x
    rwa [norm_iteratedFDeriv_zero] at this
  have h1 : ∀ x, (1 + ‖x‖) ^ (n + 1) * ‖fderiv ℝ f x‖ ≤ A := by
    intro x
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1) (n := 1)
      le_rfl le_rfl f x
    rwa [norm_iteratedFDeriv_one] at this
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => A * (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℝ)) with hg
  have gi : Integrable g := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp
  have fi : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ b : ℝ, Integrable (fun y => f (b • w + ι y)) := by
    intro w ι hι b
    refine Integrable.mono' gi ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
    · exact decay A (n + 1) f h0 _ y (key w ι hι b y)
  refine ⟨⟨∫ y, g y, fun w hw ι hι b => ?_⟩, ⟨1, (∫ y, g y) + 1, one_pos, ?_, fun w hw ι hι b b' => ?_⟩⟩
  · have := norm_integral_le_of_norm_le gi (Filter.Eventually.of_forall fun y =>
      decay A (n + 1) f h0 (b • w + ι y) y (key w ι hι b y))
    simpa [OMA.S_mo_421899.radonTransform] using this
  · have : 0 ≤ ∫ y, g y := integral_nonneg fun y => by
      simp only [hg]
      have : 0 ≤ A := le_trans (by positivity) (h0 0)
      positivity
    linarith
  · rw [Real.rpow_one]
    have hpt : ∀ y, ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ g y * |b' - b| := by
      intro y
      have hd : ∀ s : ℝ, DifferentiableAt ℝ (fun s : ℝ => f (s • w + ι y)) s := by
        intro s
        exact (f.differentiableAt).comp s ((differentiableAt_id.smul_const w).add_const _)
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => f (s • w + ι y))
        (s := Set.univ) (x := b) (y := b') (C := g y) (fun s _ => hd s) (fun s _ => ?_) convex_univ
        trivial trivial
      · simpa [Real.norm_eq_abs] using this
      · have hder : deriv (fun s : ℝ => f (s • w + ι y)) s = fderiv ℝ f (s • w + ι y) w := by
          have := ((f.differentiableAt (x := s • w + ι y)).hasFDerivAt.comp_hasDerivAt s
            (((hasDerivAt_id s).smul_const w).add_const (ι y)))
          rw [show (fun s : ℝ => f (s • w + ι y)) = (⇑f ∘ fun x : ℝ => x • w + ι y) from rfl]
          simpa using this.deriv
        rw [hder]
        calc ‖fderiv ℝ f (s • w + ι y) w‖ ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ f (s • w + ι y)‖ := by rw [hw, mul_one]
          _ ≤ g y := decay A (n + 1) (fun x => ‖fderiv ℝ f x‖) (by simpa using h1) _ y (key w ι hι s y) |>.trans_eq' (by simp)
    have := norm_integral_le_of_norm_le (gi.mul_const |b' - b|) (Filter.Eventually.of_forall hpt)
    rw [integral_sub (fi w ι hι b') (fi w ι hι b), integral_mul_const] at this
    have hpos : 0 ≤ ∫ y, g y := integral_nonneg fun y => by
      simp only [hg]
      have : 0 ≤ A := le_trans (by positivity) (h0 0)
      positivity
    simp only [OMA.S_mo_421899.radonTransform]
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (b' - b)]
