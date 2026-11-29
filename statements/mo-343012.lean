import Mathlib

/-!
# A Caratheodory-like result for infinite-dimensional simplices

Source: https://mathoverflow.net/questions/343012
Credit: @xor2k

The question (MathOverflow 343012) reads:
  Let K be a compact metric space; Delta K be the set of Borel probability measures on K endowed
  with the weak* topology; X be a closed subset of Delta K; and x_0 in cl co X (the closed convex
  hull of X).
  Question: Does there necessarily exist some closed Y ⊆ X such that x_0 in cl co Y and
  |Y| ≤ |K|?

The question text was taken from the April 2024 data dump copy of the post (the copy elides a
passage after the reduction to countably infinite K). The dump holds no answer to this question
(none was accepted); later answers were not available.

What is stated: the positive claim of the displayed Question, for every compact metric space K,
every closed X and every x_0 in the closed convex hull of X. The second, related question of the
post (a Borel Y carrying a probability measure with barycentre x_0) is not stated.

Reading choices:
* Delta K is `MeasureTheory.ProbabilityMeasure K` for the Borel sigma-algebra of K, with Mathlib's
  topology of convergence in distribution, which is the weak* topology of the post (integrals
  against bounded continuous functions; K is compact).
* Mathlib has no vector space structure on `ProbabilityMeasure K`, so the convex hull is defined
  directly: `hull X` is the set of finite convex combinations c_1 nu_1 + ... + c_n nu_n of
  members nu_i of X (weights c_i ≥ 0 with sum 1, repetitions allowed), compared as measures. The
  closed convex hull `clco X` is the closure of `hull X` in Delta K; since Delta K is weak* closed
  in the space of measures this is the closed convex hull of the post.
* |Y| ≤ |K| is the inequality of cardinal numbers `Cardinal.mk Y ≤ Cardinal.mk K`.
* K ranges over types in the lowest universe (`K : Type`); this covers all compact metric spaces
  up to homeomorphism, since they have at most continuum many points.
-/

namespace OMA.S_mo_343012

open MeasureTheory

/-- The convex hull of a set `X` of probability measures: all finite convex combinations
`∑ i, c i • ν i` with every `ν i` in `X`, weights `c i` in `[0, ∞]` and `∑ i, c i = 1`. -/
def hull {K : Type} [MeasurableSpace K] (X : Set (ProbabilityMeasure K)) :
    Set (ProbabilityMeasure K) :=
  {μ | ∃ (n : ℕ) (c : Fin n → ENNReal) (ν : Fin n → ProbabilityMeasure K),
    (∀ i, ν i ∈ X) ∧ ∑ i, c i = 1 ∧ (μ : Measure K) = ∑ i, c i • (ν i : Measure K)}

/-- The closed convex hull: the closure of the convex hull in the weak* topology
(the topology of convergence in distribution on `ProbabilityMeasure K`). -/
def clco {K : Type} [MeasurableSpace K] [TopologicalSpace K] [OpensMeasurableSpace K]
    (X : Set (ProbabilityMeasure K)) : Set (ProbabilityMeasure K) :=
  closure (hull X)

/-- For every compact metric space `K`, closed `X ⊆ Delta K` and `x₀` in the closed convex hull
of `X`, there is a closed `Y ⊆ X` with `x₀` in the closed convex hull of `Y` and `|Y| ≤ |K|`. -/
theorem main :
    ∀ (K : Type) [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (X : Set (ProbabilityMeasure K)) (x₀ : ProbabilityMeasure K),
      IsClosed X → x₀ ∈ clco X →
        ∃ Y : Set (ProbabilityMeasure K), Y ⊆ X ∧ IsClosed Y ∧ x₀ ∈ clco Y ∧
          Cardinal.mk Y ≤ Cardinal.mk K := by
  sorry

end OMA.S_mo_343012
