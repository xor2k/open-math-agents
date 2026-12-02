import OMAStatements.S_mo_368145

open Set
open scoped ContDiff

namespace OMA.Mo368145

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : E := WithLp.toLp 2 ![x, y]

@[simp] private lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] private lemma point_one (x y : ℝ) : point x y 1 = y := rfl

private lemma plane_ext {x y : E} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private abbrev coord (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

private lemma continuous_coord (i : Fin 2) : Continuous (fun x : E => x i) :=
  (coord i).continuous

private def triangle : Set E := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 / 2 + x 1 ≤ 1}

private lemma triangle_closed : IsClosed triangle :=
  (isClosed_le continuous_const (continuous_coord 0)).inter
    ((isClosed_le continuous_const (continuous_coord 1)).inter
      (isClosed_le (((continuous_coord 0).div_const 2).add (continuous_coord 1))
        continuous_const))

private lemma triangle_convex : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 / 2 + x 1 ≤ 1 at hx
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 / 2 + y 1 ≤ 1 at hy
  change 0 ≤ (a • x + b • y) 0 ∧ 0 ≤ (a • x + b • y) 1 ∧
    (a • x + b • y) 0 / 2 + (a • x + b • y) 1 ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2),
    mul_nonneg hb (sub_nonneg.mpr hy.2.2)]

private lemma interior_nonempty : (interior triangle).Nonempty := by
  let V : Set E := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 / 2 + x 1 < 1}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const (continuous_coord 0)).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt (((continuous_coord 0).div_const 2).add (continuous_coord 1))
          continuous_const))
  have hs : V ⊆ triangle := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  refine ⟨point 1 (1 / 4), interior_maximal hs ho ?_⟩
  change 0 < point 1 (1 / 4) 0 ∧ 0 < point 1 (1 / 4) 1 ∧
    point 1 (1 / 4) 0 / 2 + point 1 (1 / 4) 1 < 1
  norm_num

private lemma closure_interior_triangle : closure (interior triangle) = triangle :=
  (triangle_convex.closure_interior_eq_closure_of_nonempty_interior interior_nonempty).trans
    triangle_closed.closure_eq

private lemma triangle_bounds {x : E} (hx : x ∈ triangle) :
    0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 / 2 + x 1 ≤ 1 at hx
  exact ⟨hx.1, by linarith [hx.2.1, hx.2.2], hx.2.1, by linarith [hx.1, hx.2.2]⟩

private lemma dist_sq_coordinates (x y : E) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma sub_sq_le_bound {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ t) : (a - b) ^ 2 ≤ t ^ 2 := by
  have ht : 0 ≤ t := ha.trans ha'
  rw [← sq_abs (a - b), sq_le_sq₀ (abs_nonneg _) ht, abs_le]
  constructor <;> linarith

private lemma triangle_bounded : Bornology.IsBounded triangle := by
  apply (Metric.isBounded_iff_subset_closedBall (point 0 0)).2
  refine ⟨3, fun x hx => Metric.mem_closedBall.2 ?_⟩
  obtain ⟨hx₀, hx₀', hx₁, hx₁'⟩ := triangle_bounds hx
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3)).1
  rw [dist_sq_coordinates]
  simp only [point_zero, point_one]
  have h₀ := sub_sq_le_bound hx₀ hx₀' (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
  have h₁ := sub_sq_le_bound hx₁ hx₁' (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
  linarith

private lemma origin_mem : point 0 0 ∈ triangle := by
  change 0 ≤ point 0 0 0 ∧ 0 ≤ point 0 0 1 ∧ point 0 0 0 / 2 + point 0 0 1 ≤ 1
  norm_num

private lemma base_mem : point 2 0 ∈ triangle := by
  change 0 ≤ point 2 0 0 ∧ 0 ≤ point 2 0 1 ∧ point 2 0 0 / 2 + point 2 0 1 ≤ 1
  norm_num

private lemma top_mem : point 0 1 ∈ triangle := by
  change 0 ≤ point 0 1 0 ∧ 0 ≤ point 0 1 1 ∧ point 0 1 0 / 2 + point 0 1 1 ≤ 1
  norm_num

private lemma diameter_endpoints {x y : E} (hx : x ∈ triangle) (hy : y ∈ triangle)
    (h : dist x y ^ 2 = 5) :
    (x = point 2 0 ∧ y = point 0 1) ∨ (x = point 0 1 ∧ y = point 2 0) := by
  obtain ⟨hx₀, hx₀', hx₁, hx₁'⟩ := triangle_bounds hx
  obtain ⟨hy₀, hy₀', hy₁, hy₁'⟩ := triangle_bounds hy
  have hxsum := hx.2.2
  have hysum := hy.2.2
  rw [dist_sq_coordinates] at h
  have h₀ := sub_sq_le_bound hx₀ hx₀' hy₀ hy₀'
  have h₁ := sub_sq_le_bound hx₁ hx₁' hy₁ hy₁'
  have he₀ : (x 0 - y 0) ^ 2 = (2 : ℝ) ^ 2 := by linarith
  have he₁ : (x 1 - y 1) ^ 2 = (1 : ℝ) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he₀ with hcase | hcase
  · have x0 : x 0 = 2 := by linarith
    have y0 : y 0 = 0 := by linarith
    have x1 : x 1 = 0 := by linarith
    have y1 : y 1 = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he₁ with hp | hn <;> linarith
    exact Or.inl ⟨plane_ext x0 x1, plane_ext y0 y1⟩
  · have x0 : x 0 = 0 := by linarith
    have y0 : y 0 = 2 := by linarith
    have y1 : y 1 = 0 := by linarith
    have x1 : x 1 = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he₁ with hp | hn <;> linarith
    exact Or.inr ⟨plane_ext x0 x1, plane_ext y0 y1⟩

private lemma fixes_vertices (φ : E →ᵃⁱ[ℝ] E) (hφ : MapsTo φ triangle triangle) :
    φ (point 0 0) = point 0 0 ∧ φ (point 2 0) = point 2 0 ∧
      φ (point 0 1) = point 0 1 := by
  have hBC : dist (φ (point 2 0)) (φ (point 0 1)) ^ 2 = 5 := by
    rw [φ.isometry.dist_eq, dist_sq_coordinates]
    norm_num
  have hOB : dist (φ (point 0 0)) (φ (point 2 0)) ^ 2 = 4 := by
    rw [φ.isometry.dist_eq, dist_sq_coordinates]
    norm_num
  have hOC : dist (φ (point 0 0)) (φ (point 0 1)) ^ 2 = 1 := by
    rw [φ.isometry.dist_eq, dist_sq_coordinates]
    norm_num
  have hends := diameter_endpoints (hφ base_mem) (hφ top_mem) hBC
  let z := φ (point 0 0)
  change dist z (φ (point 2 0)) ^ 2 = 4 at hOB
  change dist z (φ (point 0 1)) ^ 2 = 1 at hOC
  have hz : z ∈ triangle := hφ origin_mem
  obtain ⟨hz₀, hz₀', hz₁, hz₁'⟩ := triangle_bounds hz
  have hsum : dist z (point 2 0) ^ 2 + dist z (point 0 1) ^ 2 = 5 := by
    rcases hends with ⟨hB, hC⟩ | ⟨hB, hC⟩ <;>
      rw [hB] at hOB <;> rw [hC] at hOC <;> linarith only [hOB, hOC]
  rw [dist_sq_coordinates, dist_sq_coordinates] at hsum
  simp only [point_zero, point_one, sub_zero] at hsum
  have hprod₀ := mul_nonneg hz₀ (sub_nonneg.mpr hz₀')
  have hprod₁ := mul_nonneg hz₁ (sub_nonneg.mpr hz₁')
  have h₀ : z 0 * (2 - z 0) = 0 := by nlinarith
  have h₁ : z 1 * (1 - z 1) = 0 := by nlinarith
  have hO : z = point 0 0 := by
    have hsum' := hz.2.2
    have hz_ne : ∀ v, v = point 2 0 ∨ v = point 0 1 → z ≠ v := by
      intro v hv he
      rcases hends with ⟨hB, hC⟩ | ⟨hB, hC⟩ <;>
        rcases hv with rfl | rfl <;>
        simp_all
    rcases mul_eq_zero.mp h₀ with h₀' | h₀' <;>
      rcases mul_eq_zero.mp h₁ with h₁' | h₁'
    · exact plane_ext h₀' h₁'
    · exact (hz_ne _ (Or.inr rfl)
        (plane_ext h₀' (by simpa using (sub_eq_zero.mp h₁').symm))).elim
    · exact (hz_ne _ (Or.inl rfl)
        (plane_ext (by simpa using (sub_eq_zero.mp h₀').symm) h₁')).elim
    · exfalso
      linarith
  refine ⟨hO, ?_⟩
  rcases hends with hends | ⟨hB, _⟩
  · exact hends
  · rw [hO, hB, dist_sq_coordinates] at hOB
    norm_num at hOB

private noncomputable def linearPart : E →L[ℝ] E :=
  (-coord 0 - (2 : ℝ) • coord 1).smulRight (point 1 0) +
    ((1 / 2 : ℝ) • coord 0).smulRight (point 0 1)

@[simp] private lemma linearPart_zero (x : E) : linearPart x 0 = -x 0 - 2 * x 1 := by
  simp [linearPart, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

@[simp] private lemma linearPart_one (x : E) : linearPart x 1 = x 0 / 2 := by
  simp [linearPart, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

-- The affine map cyclically permutes the three barycentric coordinates.
private noncomputable def turn (x : E) : E := linearPart x + point 2 0

@[simp] private lemma turn_zero (x : E) : turn x 0 = -x 0 - 2 * x 1 + 2 := by
  simp [turn, PiLp.add_apply]

@[simp] private lemma turn_one (x : E) : turn x 1 = x 0 / 2 := by
  simp [turn, PiLp.add_apply]

private lemma turn_three (x : E) : turn (turn (turn x)) = x := by
  apply plane_ext <;> simp only [turn_zero, turn_one] <;> ring

private lemma turn_maps_triangle : MapsTo turn triangle triangle := by
  intro x hx
  change 0 ≤ turn x 0 ∧ 0 ≤ turn x 1 ∧ turn x 0 / 2 + turn x 1 ≤ 1
  simp only [turn_zero, turn_one]
  exact ⟨by linarith [hx.2.2], by linarith [hx.1], by linarith [hx.2.1]⟩

private lemma turn_smooth : ContDiff ℝ ∞ turn :=
  linearPart.contDiff.add contDiff_const

private lemma turn_maps_interior : MapsTo turn (interior triangle) (interior triangle) := by
  intro x hx
  have hc : Continuous (turn ∘ turn) := turn_smooth.continuous.comp turn_smooth.continuous
  have hs : (turn ∘ turn) ⁻¹' interior triangle ⊆ triangle := by
    intro y hy
    have hh := turn_maps_triangle (interior_subset hy : turn (turn y) ∈ triangle)
    rwa [turn_three] at hh
  apply interior_maximal hs (isOpen_interior.preimage hc)
  change turn (turn (turn x)) ∈ interior triangle
  rwa [turn_three]

private noncomputable def smallEigenvalue : ℝ := (21 - Real.sqrt 377) / 8
private noncomputable def largeEigenvalue : ℝ := (21 + Real.sqrt 377) / 8

private lemma eigenvalue_facts :
    0 < smallEigenvalue ∧ smallEigenvalue < largeEigenvalue ∧
      smallEigenvalue + largeEigenvalue = 21 / 4 ∧ smallEigenvalue * largeEigenvalue = 1 := by
  have hs : 0 < Real.sqrt 377 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 377 ^ 2 = 377 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 377 < 21 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg 377)]
  unfold smallEigenvalue largeEigenvalue
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  nlinarith only [hsq]

private lemma gram_charpoly (x : E) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      fderiv ℝ turn x (EuclideanSpace.single j (1 : ℝ)) i
    (A.transpose * A).charpoly =
      (Polynomial.X - Polynomial.C ((Real.sqrt smallEigenvalue) ^ 2)) *
      (Polynomial.X - Polynomial.C ((Real.sqrt largeEigenvalue) ^ 2)) := by
  dsimp only
  have hd : fderiv ℝ turn x = linearPart :=
    (linearPart.hasFDerivAt.add_const (point 2 0)).fderiv
  rw [hd]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -2; 1 / 2, 0]
  have hM : (fun i j => linearPart (EuclideanSpace.single j (1 : ℝ)) i) = M := by
    funext i j
    fin_cases i <;> fin_cases j
    · change linearPart (EuclideanSpace.single 0 1) 0 = -1
      norm_num [EuclideanSpace.single, PiLp.single_apply]
    · change linearPart (EuclideanSpace.single 1 1) 0 = -2
      norm_num [EuclideanSpace.single, PiLp.single_apply]
    · change linearPart (EuclideanSpace.single 0 1) 1 = 1 / 2
      norm_num [EuclideanSpace.single, PiLp.single_apply]
    · change linearPart (EuclideanSpace.single 1 1) 1 = 0
      norm_num [EuclideanSpace.single, PiLp.single_apply]
  rw [hM, Matrix.charpoly_fin_two]
  have htrace : (M.transpose * M).trace = 21 / 4 := by
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, M]
  have hdet : (M.transpose * M).det = 1 := by
    norm_num [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two, M]
  obtain ⟨ha, hab, hs, hp⟩ := eigenvalue_facts
  rw [htrace, hdet, Real.sq_sqrt ha.le, Real.sq_sqrt (ha.trans hab).le, ← hs, ← hp]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

end OMA.Mo368145

open OMA.Mo368145 in
theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro h
  obtain ⟨ha, hab, _, hp⟩ := eigenvalue_facts
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, heq⟩ :=
    h (interior triangle) (Real.sqrt smallEigenvalue) (Real.sqrt largeEigenvalue)
      turn (turn ∘ turn) isOpen_interior (triangle_convex.interior.isConnected interior_nonempty)
      (triangle_bounded.subset interior_subset) (Real.sqrt_pos.2 ha)
      (Real.sqrt_lt_sqrt ha.le hab) (by rw [← Real.sqrt_mul ha.le, hp, Real.sqrt_one])
      turn_maps_interior (turn_maps_interior.comp turn_maps_interior)
      (fun x _ => turn_three x) (fun x _ => turn_three x)
      turn_smooth.contDiffOn (turn_smooth.comp turn_smooth).contDiffOn
      (fun x _ => gram_charpoly x)
  have h₁ := hφ₁.closure φ₁.continuous
  have h₂ := hφ₂.closure φ₂.continuous
  rw [closure_interior_triangle] at h₁ h₂
  have he : EqOn (fun x => φ₁ (turn (φ₂ x))) (turn ∘ turn) (interior triangle) := heq
  have he' := he.closure (φ₁.continuous.comp (turn_smooth.continuous.comp φ₂.continuous))
    (turn_smooth.continuous.comp turn_smooth.continuous)
  rw [closure_interior_triangle] at he'
  have hO := he' origin_mem
  change φ₁ (turn (φ₂ (point 0 0))) = turn (turn (point 0 0)) at hO
  have hB : turn (point 0 0) = point 2 0 := by
    apply plane_ext <;> norm_num
  have hC : turn (point 2 0) = point 0 1 := by
    apply plane_ext <;> norm_num
  rw [(fixes_vertices φ₂ h₂).1, hB, (fixes_vertices φ₁ h₁).2.1, hC] at hO
  have hcoord := congrArg (fun x : E => x 0) hO
  norm_num at hcoord

