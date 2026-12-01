import OMAStatements.S_mo_235381

namespace OMA.S_mo_235381

open MeasureTheory Set
open scoped BoundedContinuousFunction

variable {n : ℕ}

private noncomputable def rayleigh (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2

-- adapted from `gJ` in proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H2.lean
private lemma integrable_potential_mul_sq {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) (hf : Continuous f) : Integrable (fun x => f x * u x ^ 2) := by
  apply (hf.mul (hu.1.continuous.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  simpa only [pow_two] using hu.2.1.mul_right (f' := u)

private lemma rayleigh_le_add (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ tests n) {c : ℝ}
    (h : ∀ x, V x ≤ W x + c) : rayleigh V u ≤ rayleigh W u + c := by
  have hle : (∫ x, V x * u x ^ 2) ≤ ∫ x, (W x + c) * u x ^ 2 := integral_mono
    (integrable_potential_mul_sq hu V.continuous)
    (integrable_potential_mul_sq hu (W.continuous.add continuous_const))
    (fun x => mul_le_mul_of_nonneg_right (h x) (sq_nonneg (u x)))
  have hnorm : (∫ x, u x ^ 2) = 1 := hu.2.2
  simp only [add_mul] at hle
  rw [integral_add (integrable_potential_mul_sq hu W.continuous)
    (integrable_potential_mul_sq hu continuous_const), integral_const_mul, hnorm, mul_one] at hle
  simpa only [rayleigh, add_assoc] using add_le_add_right hle (∫ x, ‖fderiv ℝ u x‖ ^ 2)

private lemma rayleigh_bddBelow (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    BddBelow (rayleigh V '' tests n) := by
  refine ⟨-‖V‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hkinetic : 0 ≤ rayleigh (0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) u := by
    simp only [rayleigh, BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul,
      integral_zero, add_zero]
    exact integral_nonneg (fun x => sq_nonneg ‖fderiv ℝ u x‖)
  have hbound := rayleigh_le_add 0 V hu (c := ‖V‖) (fun x => by
    change 0 ≤ V x + ‖V‖
    linarith only [V.neg_norm_le_apply x])
  show -‖V‖ ≤ rayleigh V u
  linarith only [hkinetic, hbound]

private lemma ground_sub_le (hn : (tests n).Nonempty)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) : ground n V - ground n W ≤ ‖V - W‖ := by
  have h : ground n V - ‖V - W‖ ≤ ground n W := by
    change _ ≤ sInf (rayleigh W '' tests n)
    apply le_csInf (hn.image _)
    rintro _ ⟨u, hu, rfl⟩
    have hV : ground n V ≤ rayleigh V u :=
      csInf_le (rayleigh_bddBelow V) (mem_image_of_mem _ hu)
    have hVW := rayleigh_le_add V W hu (c := ‖V - W‖) (fun x => by
      have hx := (V - W).apply_le_norm x
      change V x - W x ≤ ‖V - W‖ at hx
      linarith only [hx])
    linarith only [hV, hVW]
  linarith only [h]

end OMA.S_mo_235381

open OMA.S_mo_235381 in
theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hn V W
  refine abs_le.mpr ⟨?_, ground_sub_le hn V W⟩
  have h := ground_sub_le hn W V
  rw [norm_sub_rev W V] at h
  linarith only [h]
