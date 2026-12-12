import OMAStatements.S_mo_85591
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory OMA.S_mo_85591

theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  intro X _ μ ρ hae heq
  have pos : ∀ f : BoundedMeasurable X, (∀ᵐ x ∂μ, 0 ≤ (f : X → ℝ) x) →
      ∀ x, 0 ≤ (ρ f : X → ℝ) x := by
    intro f hf x
    obtain ⟨hm, C, hC⟩ := f.property
    let s : BoundedMeasurable X :=
      ⟨fun y => Real.sqrt ((f : X → ℝ) y), hm.sqrt, Real.sqrt C, fun y => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC y))⟩
    have hs : ρ (s * s) = ρ f :=
      heq _ _ (hf.mono fun y hy => Real.mul_self_sqrt hy)
    rw [← hs, map_mul]
    exact mul_self_nonneg ((ρ s : X → ℝ) x)
  have mono : ∀ f g : BoundedMeasurable X,
      (∀ᵐ x ∂μ, (f : X → ℝ) x ≤ (g : X → ℝ) x) →
      ∀ x, (ρ f : X → ℝ) x ≤ (ρ g : X → ℝ) x := by
    intro f g h x
    have hx := pos (g - f) (h.mono fun y hy => sub_nonneg.mpr hy) x
    rw [map_sub] at hx
    exact sub_nonneg.mp hx
  refine ⟨fun f => heq _ _ (hae f), pos, mono, ?_⟩
  intro f c h x
  have hx := mono f (algebraMap ℝ (BoundedMeasurable X) c) h x
  rw [ρ.commutes] at hx
  exact hx
