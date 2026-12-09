import Mathlib

open ProbabilityTheory MeasureTheory

/-- Scalar form of the Gaussian chance constraint.  Here `ξᵀx ~ N(m, v)`, where `m = ξ̄ᵀx`
and `v = xᵀΣx ≠ 0`, so `√v = ‖Σ^{1/2} x‖`.  The number `q = Φ⁻¹(1-ε)` is characterized by
`P(N(0,1) ≥ q) = ε`.  Then `P(ξᵀx ≥ b) ≤ ε ↔ b - m ≥ q * √v`. -/
theorem main (m b ε q : ℝ) (v : NNReal) (hv : v ≠ 0)
    (hq : gaussianReal 0 1 (Set.Ici q) = ENNReal.ofReal ε) :
    gaussianReal m v (Set.Ici b) ≤ ENNReal.ofReal ε ↔ q * Real.sqrt v ≤ b - m := by sorry