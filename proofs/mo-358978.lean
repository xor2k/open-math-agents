import OMAStatements.S_mo_358978
import Mathlib

open OMA.S_mo_358978

private lemma rel_refl (M : Type) [MetricSpace M] : OMA.S_mo_358978.Rel M M := by
  refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · intro x y
    simp
  · intro z
    exact ⟨z, by simp⟩

private lemma rel_symm (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂] :
    OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₁ := by
  rintro ⟨φ, A, B, C, hA, hB, hC, hdist, hsurj⟩
  choose ψ hψ using hsurj
  have hA_pos : 0 < A := by linarith
  refine ⟨ψ, A, A * (2 * C + B), A * (C + B), hA, by positivity, by positivity, ?_, ?_⟩
  · intro u v
    have h1 := (hdist (ψ u) (ψ v)).1
    have h2 := (hdist (ψ u) (ψ v)).2
    have hu : dist u (φ (ψ u)) ≤ C := hψ u
    have hv : dist v (φ (ψ v)) ≤ C := hψ v
    have htri1 : dist (φ (ψ u)) (φ (ψ v)) ≤ dist u v + 2 * C := by
      have h_le : dist (φ (ψ u)) (φ (ψ v)) ≤ dist (φ (ψ u)) u + dist u v + dist v (φ (ψ v)) :=
        dist_triangle4 (φ (ψ u)) u v (φ (ψ v))
      rw [dist_comm (φ (ψ u)) u] at h_le
      linarith
    have htri2 : dist u v ≤ dist (φ (ψ u)) (φ (ψ v)) + 2 * C := by
      have h_le : dist u v ≤ dist u (φ (ψ u)) + dist (φ (ψ u)) (φ (ψ v)) + dist (φ (ψ v)) v :=
        dist_triangle4 u (φ (ψ u)) (φ (ψ v)) v
      rw [dist_comm (φ (ψ v)) v] at h_le
      linarith
    constructor
    · have h_mul : dist u v - (2 * C + B) ≤ A * dist (ψ u) (ψ v) := by linarith
      have h_div : (dist u v - (2 * C + B)) / A ≤ dist (ψ u) (ψ v) :=
        (div_le_iff₀ hA_pos).mpr (by linarith)
      have h_bound : (2 * C + B) / A ≤ A * (2 * C + B) := by
        have h_cb : 0 ≤ 2 * C + B := by positivity
        have h_1A : (2 * C + B) / A ≤ 2 * C + B := div_le_self h_cb hA
        have h_A1 : 2 * C + B ≤ A * (2 * C + B) := le_mul_of_one_le_left h_cb hA
        linarith
      linarith [show (dist u v - (2 * C + B)) / A = 1 / A * dist u v - (2 * C + B) / A by ring]
    · have h_div : 1 / A * dist (ψ u) (ψ v) ≤ dist u v + 2 * C + B := by linarith
      have h_mul : dist (ψ u) (ψ v) ≤ A * (dist u v + 2 * C + B) := by
        have := mul_le_mul_of_nonneg_left h_div hA_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hA_pos.ne', one_mul] at this
      linarith
  · intro x
    refine ⟨φ x, ?_⟩
    have h1 := (hdist x (ψ (φ x))).1
    have hψ_fx : dist (φ x) (φ (ψ (φ x))) ≤ C := hψ (φ x)
    have h_div : 1 / A * dist x (ψ (φ x)) ≤ C + B := by linarith
    have h_mul : dist x (ψ (φ x)) ≤ A * (C + B) := by
      have := mul_le_mul_of_nonneg_left h_div hA_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hA_pos.ne', one_mul] at this
    exact h_mul

private lemma rel_trans (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃] :
    OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₃ → OMA.S_mo_358978.Rel M₁ M₃ := by
  rintro ⟨φ₁, A₁, B₁, C₁, hA₁, hB₁, hC₁, hdist₁, hsurj₁⟩
  rintro ⟨φ₂, A₂, B₂, C₂, hA₂, hB₂, hC₂, hdist₂, hsurj₂⟩
  have hA₁_pos : 0 < A₁ := by linarith
  have hA₂_pos : 0 < A₂ := by linarith
  refine ⟨φ₂ ∘ φ₁, A₁ * A₂, A₂ * B₁ + B₂, C₂ + A₂ * C₁ + B₂,
    by nlinarith, by positivity, by positivity, ?_, ?_⟩
  · intro x y
    dsimp only [Function.comp_apply]
    have h1 := hdist₁ x y
    have h2 := hdist₂ (φ₁ x) (φ₁ y)
    constructor
    · have h_inv : 0 ≤ 1 / A₂ := by positivity
      have h_mul := mul_le_mul_of_nonneg_left h1.1 h_inv
      have h_bound : B₁ / A₂ ≤ A₂ * B₁ := by
        have h_1 : B₁ / A₂ ≤ B₁ := div_le_self hB₁ hA₂
        have h_2 : B₁ ≤ A₂ * B₁ := le_mul_of_one_le_left hB₁ hA₂
        linarith
      have h_eq : 1 / A₂ * (1 / A₁ * dist x y - B₁) = 1 / (A₁ * A₂) * dist x y - B₁ / A₂ := by
        ring
      linarith
    · have h_mul := mul_le_mul_of_nonneg_left h1.2 hA₂_pos.le
      linarith
  · intro w
    dsimp only [Function.comp_apply]
    obtain ⟨y, hy⟩ := hsurj₂ w
    obtain ⟨x, hx⟩ := hsurj₁ y
    refine ⟨x, ?_⟩
    have h_tri : dist w (φ₂ (φ₁ x)) ≤ dist w (φ₂ y) + dist (φ₂ y) (φ₂ (φ₁ x)) :=
      dist_triangle w (φ₂ y) (φ₂ (φ₁ x))
    have h2 := (hdist₂ y (φ₁ x)).2
    have h_mul := mul_le_mul_of_nonneg_left hx hA₂_pos.le
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_358978.main :=
  ⟨rel_refl, rel_symm, rel_trans⟩
