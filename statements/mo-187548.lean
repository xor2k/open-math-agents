import Mathlib

namespace OMA.S_mo_187548

open Filter Metric Set
open scoped Topology ContDiff

/-- The conformal metric is exp (2 * u) times the Euclidean metric. -/
noncomputable def gaussCurvature (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  -Real.exp (-(2 * u z)) * Laplacian.laplacian u z

noncomputable def curveLength (u : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (u (γ t)) * ‖deriv γ t‖

/-- Distance from each fixed point tends to infinity at the puncture,
expressed by a uniform lower bound on lengths of joining curves. -/
def CompleteAtZero (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ p ∈ U, ∀ R : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    ∀ γ : ℝ → ℂ, ContDiff ℝ 1 γ → MapsTo γ (Icc 0 1) U →
      γ 0 = p → γ 1 = z → R ≤ curveLength u γ

/-- Completeness is essential for the classification of germs. -/
def CompletePinchedGerm (u : ℂ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    let U := ball (0 : ℂ) r \ {0}
    ContDiffOn ℝ ∞ u U ∧ CompleteAtZero u U ∧
      ∃ a b : ℝ, a ≤ b ∧ b < 0 ∧ ∀ z ∈ U, gaussCurvature u z ∈ Icc a b

def BiLipschitzAtZero (u v : ℂ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    Real.exp (2 * u z) / Real.exp (2 * v z) ∈ Icc c C

theorem main : ∀ u v : ℂ → ℝ, CompletePinchedGerm u → CompletePinchedGerm v →
    BiLipschitzAtZero u v := by sorry

end OMA.S_mo_187548
