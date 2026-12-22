import OMAStatements.S_mo_354110

open DirectSum OMA.S_mo_354110

namespace OMA_Helpers

variable {A : Type} [Ring A] [Algebra ℚ A]
  (𝒜 : ℤ → Submodule ℚ A) [Decomposition 𝒜]

noncomputable def scale (r : ℚ) : A →ₗ[ℚ] A :=
  (DirectSum.toModule ℚ ℤ A (fun n => (r ^ n) • (𝒜 n).subtype)).comp
    (decomposeLinearEquiv 𝒜).toLinearMap

lemma scale_apply (r : ℚ) {n : ℤ} {x : A} (hx : x ∈ 𝒜 n) :
    scale 𝒜 r x = (r ^ n) • x := by
  rw [scale, LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply,
    decompose_of_mem _ hx, ← lof_eq_of ℚ, toModule_lof]
  rfl

lemma graded_ext (f g : A →ₗ[ℚ] A)
    (h : ∀ n x, x ∈ 𝒜 n → f x = g x) (x : A) : f x = g x := by
  induction x using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m => exact h _ _ m.property
  | add x y hx hy => simp only [map_add, hx, hy]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_354110.main := by
  intro A _ _ 𝒜 _ d hd hne
  let c : ℕ → ℚ := fun k => k + 1
  have inj : Function.Injective (fun k => c k • d) := by
    intro i j hij
    have e : c i = c j := smul_left_injective ℚ hne hij
    exact_mod_cast add_right_cancel (show (i : ℚ) + 1 = j + 1 from e)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨k, rfl⟩
  let r := c k
  have hr : r ≠ 0 := by unfold r c; positivity
  obtain ⟨hdeg, hsq, hmul⟩ := hd
  refine ⟨⟨?_, ?_, ?_⟩, scale 𝒜 r, scale 𝒜 r⁻¹, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    exact (𝒜 _).smul_mem _ (hdeg n x hx)
  · intro x
    simp [hsq]
  · intro n x y hx
    simp only [LinearMap.smul_apply, hmul n x y hx, smul_add, smul_mul_assoc,
      mul_smul_comm]
    rw [smul_comm (c k)]
  · intro n x hx
    rw [scale_apply _ _ hx]
    exact (𝒜 _).smul_mem _ hx
  · intro n x hx
    rw [scale_apply _ _ hx]
    exact (𝒜 _).smul_mem _ hx
  · simp
  · simp
  · refine graded_ext 𝒜 ((scale 𝒜 r).comp d) ((r • d).comp (scale 𝒜 r)) ?_
    intro n x hx
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, scale_apply _ _ hx,
      scale_apply _ _ (hdeg n x hx), map_smul, smul_smul, zpow_add₀ hr, zpow_one]
  · refine graded_ext 𝒜 ((scale 𝒜 r⁻¹).comp (r • d)) (d.comp (scale 𝒜 r⁻¹)) ?_
    intro n x hx
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, scale_apply _ _ hx,
      scale_apply _ _ (hdeg n x hx), smul_smul, zpow_add₀ (inv_ne_zero hr), zpow_one]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  · intro x
    simp only [LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero]
    refine graded_ext 𝒜 ((scale 𝒜 r⁻¹).comp (scale 𝒜 r)) LinearMap.id ?_ x
    intro n y hy
    simp [scale_apply _ _ hy, smul_smul, zpow_ne_zero _ hr]
  · intro x
    simp only [LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero]
    refine graded_ext 𝒜 ((scale 𝒜 r).comp (scale 𝒜 r⁻¹)) LinearMap.id ?_ x
    intro n y hy
    simp [scale_apply _ _ hy, smul_smul, zpow_ne_zero _ hr]
