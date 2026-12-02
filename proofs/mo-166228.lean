import OMAStatements.S_mo_166228
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_166228

-- A strict linear minimum is a corner, since the other points lie in an open half-space.
-- adapted from `OMA.planar_convex_of_increasing_slopes` in proofs/Erdos107.variants.ersz_bounds.lean
private theorem corner_of_linear_min {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hp : p ∈ T)
    (hL : ∀ q ∈ T, q ≠ p → L p < L q) : IsCorner T p := by
  refine ⟨hp, fun h => ?_⟩
  have hsub : T \ {p} ⊆ {q | L p < L q} := fun q hq => hL q hq.1 hq.2
  exact (lt_irrefl (L p)) (convexHull_min hsub (convex_halfSpace_gt L.isLinear (L p)) h)

private theorem rectangle_corners (a b : ℝ) (hab : a < b) :
    ∀ p ∈ ({(a, 0), (b, 0), (b, 1), (a, 1)} : Set (ℝ × ℝ)),
      IsCorner {(a, 0), (b, 0), (b, 1), (a, 1)} p := by
  let X := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  case' inl => refine corner_of_linear_min (X + Y) (by simp) ?_
  case' inr.inl => refine corner_of_linear_min (Y - X) (by simp) ?_
  case' inr.inr.inl => refine corner_of_linear_min (-(X + Y)) (by simp) ?_
  case' inr.inr.inr => refine corner_of_linear_min (X - Y) (by simp) ?_
  all_goals
    intro q hq hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (hne rfl).elim
      | simp [X, Y] <;> linarith

-- Each interior point of a horizontal segment is a convex combination of its endpoints.
private theorem not_corner_between_horizontal_endpoints {T : Set (ℝ × ℝ)} {x y : ℝ}
    (hx₀ : 0 < x) (hx₃ : x < 3) (h₀ : (0, y) ∈ T) (h₃ : (3, y) ∈ T) :
    ¬ IsCorner T (x, y) := by
  intro hcorner
  apply hcorner.2
  have hleft : (0, y) ∈ T \ {(x, y)} := ⟨h₀, fun he =>
    (ne_of_lt hx₀) (congrArg Prod.fst (Set.mem_singleton_iff.mp he))⟩
  have hright : (3, y) ∈ T \ {(x, y)} := ⟨h₃, fun he =>
    (ne_of_gt hx₃) (congrArg Prod.fst (Set.mem_singleton_iff.mp he))⟩
  refine (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hleft) (subset_convexHull ℝ _ hright) ?_
  refine ⟨1 - x / 3, x / 3, by linarith, by linarith, by ring, ?_⟩
  apply Prod.ext
  · change (1 - x / 3) * 0 + (x / 3) * 3 = x
    ring
  · change (1 - x / 3) * y + (x / 3) * y = y
    ring

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨rectangle_corners 0 1 (by norm_num), rectangle_corners 2 3 (by norm_num), ?_⟩
  have edge_point (x y : ℝ) (hx₀ : 0 < x) (hx₃ : x < 3) (hy : y = 0 ∨ y = 1) :
      ¬ IsCorner (G₁ ∪ G₂) (x, y) := by
    apply not_corner_between_horizontal_endpoints hx₀ hx₃
    · apply Set.mem_union_left
      rcases hy with rfl | rfl <;> simp [G₁]
    · apply Set.mem_union_right
      rcases hy with rfl | rfl <;> simp [G₂]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> apply edge_point <;> norm_num
