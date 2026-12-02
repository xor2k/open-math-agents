import OMAStatements.S_arxiv_2509_08190
import Mathlib

open Real Matrix Set OMA.S_arxiv_2509_08190

namespace TetrahedronPassage

noncomputable section

private abbrev a : ℝ := √2
private abbrev b : ℝ := √3
private abbrev k : ℝ := √6 / (1 + a)

private theorem a_sq : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem b_sq : b ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem one_le_a : 1 ≤ a := by
  nlinarith [a_sq, Real.sqrt_nonneg (2 : ℝ)]
private theorem one_le_b : 1 ≤ b := by
  nlinarith [b_sq, Real.sqrt_nonneg (3 : ℝ)]
private theorem a_le_two : a ≤ 2 := by
  nlinarith [a_sq, Real.sqrt_nonneg (2 : ℝ)]
private theorem b_le_two : b ≤ 2 := by
  nlinarith [b_sq, Real.sqrt_nonneg (3 : ℝ)]

private theorem sqrt_one_eighth : √(1 / 8 : ℝ) = a / 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  nlinarith [a_sq, Real.sqrt_nonneg (1 / 8 : ℝ), Real.sqrt_nonneg (2 : ℝ)]

private theorem sqrt_three_fourths : √(3 / 4 : ℝ) = b / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  nlinarith [b_sq, Real.sqrt_nonneg (3 / 4 : ℝ), Real.sqrt_nonneg (3 : ℝ)]

private theorem sqrt_nine_eighths : √(9 / 8 : ℝ) = 3 * a / 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 9 / 8 by norm_num)
  nlinarith [a_sq, Real.sqrt_nonneg (9 / 8 : ℝ), Real.sqrt_nonneg (2 : ℝ)]

private abbrev A : Fin 3 → ℝ := ![0, 1, -a / 4]
private abbrev B : Fin 3 → ℝ := ![b / 2, -1 / 2, -a / 4]
private abbrev C : Fin 3 → ℝ := ![-b / 2, -1 / 2, -a / 4]
private abbrev D : Fin 3 → ℝ := ![0, 0, 3 * a / 4]
private abbrev vertices : Set (Fin 3 → ℝ) := {A, B, C, D}

private theorem tetrahedron_eq : tetrahedron = convexHull ℝ vertices := by
  simp only [tetrahedron, vertices, A, B, C, D, sqrt_one_eighth, sqrt_three_fourths,
    sqrt_nine_eighths, neg_div]

private theorem A_mem : A ∈ tetrahedron :=
  tetrahedron_eq ▸ subset_convexHull ℝ vertices (by simp)

private theorem B_mem : B ∈ tetrahedron :=
  tetrahedron_eq ▸ subset_convexHull ℝ vertices (by simp)

private theorem D_mem : D ∈ tetrahedron :=
  tetrahedron_eq ▸ subset_convexHull ℝ vertices (by simp)

private theorem proj_zero (θ φ : ℝ) (p : Fin 3 → ℝ) :
    (Mproj θ φ *ᵥ p) 0 =
      sin φ * p 0 + sin θ * cos φ * p 1 + cos θ * cos φ * p 2 := by
  simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

private theorem proj_one (θ φ : ℝ) (p : Fin 3 → ℝ) :
    (Mproj θ φ *ᵥ p) 1 = cos θ * p 1 - sin θ * p 2 := by
  simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private theorem rot_zero (α : ℝ) (p : Fin 2 → ℝ) :
    (Rot α *ᵥ p) 0 = cos α * p 0 - sin α * p 1 := by
  simp [Rot, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem rot_one (α : ℝ) (p : Fin 2 → ℝ) :
    (Rot α *ᵥ p) 1 = sin α * p 0 + cos α * p 1 := by
  simp [Rot, mulVec, dotProduct, Fin.sum_univ_two]

private theorem point_bound {p : Fin 3 → ℝ} (hp : p ∈ tetrahedron) (i : Fin 3) :
    |p i| ≤ 2 := by
  have hbox : tetrahedron ⊆ Set.univ.pi (fun _ : Fin 3 => Icc (-2 : ℝ) 2) := by
    rw [tetrahedron_eq]
    refine convexHull_min ?_ (convex_pi fun _ _ => convex_Icc _ _)
    intro q hq
    simp only [vertices, mem_insert_iff, mem_singleton_iff] at hq
    obtain rfl | rfl | rfl | rfl := hq <;>
      rw [mem_pi] <;> intro j _ <;> fin_cases j <;>
      simp [A, B, C, D, mem_Icc] <;>
      (try constructor) <;> linarith [one_le_a, one_le_b, a_le_two, b_le_two]
  exact abs_le.mpr ((hbox hp) i (mem_univ i))

private theorem abs_mul_bound {x y m n : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ n) :
    |x * y| ≤ m * n := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem projection_bound {p : Fin 3 → ℝ} (hp : p ∈ tetrahedron)
    (θ φ : ℝ) (i : Fin 2) : |(Mproj θ φ *ᵥ p) i| ≤ 6 := by
  fin_cases i
  · change |(Mproj θ φ *ᵥ p) 0| ≤ 6
    rw [proj_zero]
    have h₀ := abs_mul_bound (abs_sin_le_one φ) (point_bound hp 0)
    have h₁ := abs_mul_bound
      (abs_mul_bound (abs_sin_le_one θ) (abs_cos_le_one φ)) (point_bound hp 1)
    have h₂ := abs_mul_bound
      (abs_mul_bound (abs_cos_le_one θ) (abs_cos_le_one φ)) (point_bound hp 2)
    linarith [abs_add_le (sin φ * p 0) (sin θ * cos φ * p 1),
      abs_add_le (sin φ * p 0 + sin θ * cos φ * p 1) (cos θ * cos φ * p 2)]
  · change |(Mproj θ φ *ᵥ p) 1| ≤ 6
    rw [proj_one]
    have h₁ := abs_mul_bound (abs_cos_le_one θ) (point_bound hp 1)
    have h₂ := abs_mul_bound (abs_sin_le_one θ) (point_bound hp 2)
    linarith [abs_sub (cos θ * p 1) (sin θ * p 2)]

private abbrev admissible (x : Fin 7 → ℝ) : Set ℝ :=
  {m : ℝ | 0 ≤ m ∧
    (fun p => m • Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) '' tetrahedron ⊆
      (fun p => Mproj (x 5) (x 6) *ᵥ p) '' tetrahedron}

private theorem admissible_bound (x : Fin 7 → ℝ) {m : ℝ} (hm : m ∈ admissible x) : m ≤ 56 := by
  let f (p : Fin 3 → ℝ) :=
    m • Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))
  have hf {p : Fin 3 → ℝ} (hp : p ∈ tetrahedron) (i : Fin 2) : |f p i| ≤ 6 := by
    obtain ⟨q, hq, eq⟩ := hm.2 ⟨p, hp, rfl⟩
    change Mproj (x 5) (x 6) *ᵥ q = f p at eq
    rw [← eq]
    exact projection_bound hq _ _ _
  have unrotate (p : Fin 3 → ℝ) :
      cos (x 4) * f p 1 - sin (x 4) * f p 0 =
        m * (Mproj (x 2) (x 3) *ᵥ p) 1 + m * (cos (x 4) * x 1 - sin (x 4) * x 0) := by
    simp only [f, OMA.S_arxiv_2509_08190.Trans, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, rot_zero, rot_one]
    linear_combination
      m * (Mproj (x 2) (x 3) *ᵥ p) 1 * Real.sin_sq_add_cos_sq (x 4)
  have diff {p q : Fin 3 → ℝ} (hp : p ∈ tetrahedron) (hq : q ∈ tetrahedron) :
      |m * ((Mproj (x 2) (x 3) *ᵥ p) 1 - (Mproj (x 2) (x 3) *ᵥ q) 1)| ≤ 24 := by
    have d (i : Fin 2) : |f p i - f q i| ≤ 12 := by
      linarith [abs_sub (f p i) (f q i), hf hp i, hf hq i]
    have h₁ := abs_mul_bound (abs_cos_le_one (x 4)) (d 1)
    have h₀ := abs_mul_bound (abs_sin_le_one (x 4)) (d 0)
    have e : m * ((Mproj (x 2) (x 3) *ᵥ p) 1 - (Mproj (x 2) (x 3) *ᵥ q) 1) =
        cos (x 4) * (f p 1 - f q 1) - sin (x 4) * (f p 0 - f q 0) := by
      linear_combination unrotate q - unrotate p
    rw [e]
    linarith [abs_sub (cos (x 4) * (f p 1 - f q 1)) (sin (x 4) * (f p 0 - f q 0))]
  have hc : |m * cos (x 2)| ≤ 16 := by
    have h := diff A_mem B_mem
    rw [proj_one, proj_one] at h
    change |m * (cos (x 2) * 1 - sin (x 2) * (-a / 4) -
      (cos (x 2) * (-1 / 2) - sin (x 2) * (-a / 4)))| ≤ 24 at h
    rw [show m * (cos (x 2) * 1 - sin (x 2) * (-a / 4) -
        (cos (x 2) * (-1 / 2) - sin (x 2) * (-a / 4))) =
        (3 / 2) * (m * cos (x 2)) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
    linarith
  have hs : |m * sin (x 2)| ≤ 40 := by
    have h := diff A_mem D_mem
    rw [proj_one, proj_one] at h
    change |m * (cos (x 2) * 1 - sin (x 2) * (-a / 4) -
      (cos (x 2) * 0 - sin (x 2) * (3 * a / 4)))| ≤ 24 at h
    have e : m * (cos (x 2) * 1 - sin (x 2) * (-a / 4) -
        (cos (x 2) * 0 - sin (x 2) * (3 * a / 4))) =
        m * cos (x 2) + a * (m * sin (x 2)) := by ring
    rw [e] at h
    have ht : |a * (m * sin (x 2))| ≤ 40 := by
      calc
        _ = |(m * cos (x 2) + a * (m * sin (x 2))) - m * cos (x 2)| := by
          congr 1
          ring
        _ ≤ _ := by linarith [abs_sub (m * cos (x 2) + a * (m * sin (x 2))) (m * cos (x 2))]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _)] at ht
    calc
      _ = 1 * |m * sin (x 2)| := by ring
      _ ≤ a * |m * sin (x 2)| := mul_le_mul_of_nonneg_right one_le_a (abs_nonneg _)
      _ ≤ _ := ht
  have e : m = cos (x 2) * (m * cos (x 2)) + sin (x 2) * (m * sin (x 2)) := by
    linear_combination -m * Real.sin_sq_add_cos_sq (x 2)
  have h₁ := abs_mul_bound (abs_cos_le_one (x 2)) hc
  have h₂ := abs_mul_bound (abs_sin_le_one (x 2)) hs
  calc
    m = |m| := (abs_of_nonneg hm.1).symm
    _ ≤ 56 := by
      rw [e]
      linarith [abs_add_le (cos (x 2) * (m * cos (x 2))) (sin (x 2) * (m * sin (x 2)))]

private theorem mu_bound (x : Fin 7 → ℝ) : mu tetrahedron x ≤ 56 := by
  change sSup (admissible x) ≤ 56
  by_cases hn : (admissible x).Nonempty
  · exact csSup_le hn fun _ hm => admissible_bound x hm
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

private theorem scale_eq : k = a * b * (a - 1) := by
  have h : √(6 : ℝ) = a * b := by
    change √(6 : ℝ) = √(2 : ℝ) * √(3 : ℝ)
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  change √(6 : ℝ) / (1 + a) = _
  rw [h]
  apply (div_eq_iff (by linarith [one_le_a] : 1 + a ≠ 0)).2
  linear_combination -(a * b) * a_sq

private theorem a_cube : a ^ 3 = 2 * a := by
  linear_combination a * a_sq

private theorem angle_of_sin_cos {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) (hc : 0 ≤ c) :
    ∃ θ : ℝ, sin θ = s ∧ cos θ = c := by
  have hs : sin (arcsin s) = s :=
    sin_arcsin (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
  refine ⟨arcsin s, hs, (sq_eq_sq₀ (cos_arcsin_nonneg s) hc).mp ?_⟩
  have he := sin_sq_add_cos_sq (arcsin s)
  rw [hs] at he
  linarith

private theorem inner_angles :
    ∃ θ φ : ℝ, sin θ = -b / 3 ∧ cos θ = a * b / 3 ∧
      sin φ = (2 + a) * b / 6 ∧ cos φ = (2 - a) * b / 6 := by
  obtain ⟨θ, hsθ, hcθ⟩ := angle_of_sin_cos (s := -b / 3) (c := a * b / 3)
    (by linear_combination (b ^ 2 / 9) * a_sq + b_sq / 3)
    (by positivity)
  obtain ⟨φ, hsφ, hcφ⟩ := angle_of_sin_cos (s := (2 + a) * b / 6) (c := (2 - a) * b / 6)
    (by linear_combination (b ^ 2 / 18) * a_sq + b_sq / 3)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr a_le_two) (by positivity)) (by norm_num))
  exact ⟨θ, φ, hsθ, hcθ, hsφ, hcφ⟩

private abbrev shift : ℝ := (a - 1) * b / 6
private abbrev edgeWeight : ℝ := 3 - 2 * a

private theorem outer_projection (p : Fin 3 → ℝ) :
    Mproj 0 (π / 2) *ᵥ p = ![p 0, p 1] := by
  ext i
  fin_cases i
  · change (Mproj 0 (π / 2) *ᵥ p) 0 = p 0
    simp [proj_zero]
  · change (Mproj 0 (π / 2) *ᵥ p) 1 = p 1
    simp [proj_one]

private theorem rot_zero_angle (p : Fin 2 → ℝ) : Rot 0 *ᵥ p = p := by
  ext i
  fin_cases i
  · change (Rot 0 *ᵥ p) 0 = p 0
    simp [rot_zero]
  · change (Rot 0 *ᵥ p) 1 = p 1
    simp [rot_one]

private def innerMap (θ φ : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  k • ((Mproj θ φ).mulVecLin.toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) ![0, shift])

private theorem innerMap_apply (θ φ : ℝ) (p : Fin 3 → ℝ) :
    innerMap θ φ p = k • ((Mproj θ φ *ᵥ p) + ![0, shift]) := rfl

private theorem inner_vertex_projections (θ φ : ℝ)
    (hsθ : sin θ = -b / 3) (hcθ : cos θ = a * b / 3)
    (hsφ : sin φ = (2 + a) * b / 6) (hcφ : cos φ = (2 - a) * b / 6) :
    Mproj θ φ *ᵥ A = ![-((2 - a) / 4), a * b / 4] ∧
    Mproj θ φ *ᵥ B = ![(2 + a) / 4, -(a * b / 4)] ∧
    Mproj θ φ *ᵥ C = ![-((2 + a) / 4), -(a * b / 4)] ∧
    Mproj θ φ *ᵥ D = ![(2 - a) / 4, a * b / 4] := by
  have h₀ (p : Fin 3 → ℝ) :
      (Mproj θ φ *ᵥ p) 0 = (2 + a) * b / 6 * p 0 + (a - 2) / 6 * p 1 + (a - 1) / 3 * p 2 := by
    rw [proj_zero, hsθ, hcθ, hsφ, hcφ]
    ring_nf
    simp only [a_sq, b_sq]
    ring
  have h₁ (p : Fin 3 → ℝ) : (Mproj θ φ *ᵥ p) 1 = a * b / 3 * p 1 + b / 3 * p 2 := by
    rw [proj_one, hsθ, hcθ]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [h₀, h₁, A, B, C, D] <;>
    ring_nf <;> simp only [a_sq, b_sq] <;> ring

private theorem wide_side : k * ((2 + a) / 4) = b / 2 := by
  rw [scale_eq]
  ring_nf
  simp only [a_sq, a_cube]
  ring

private theorem narrow_side : k * ((2 - a) / 4) = edgeWeight * (b / 2) := by
  rw [scale_eq]
  ring_nf
  simp only [a_sq, a_cube]
  ring

private theorem top_height : k * (a * b / 4 + shift) = (1 - edgeWeight) + edgeWeight * (-1 / 2) := by
  rw [scale_eq]
  unfold shift edgeWeight
  ring_nf
  simp only [a_sq, b_sq, a_cube]
  ring

private theorem bottom_height : k * (-(a * b / 4) + shift) = -1 / 2 := by
  rw [scale_eq]
  unfold shift
  ring_nf
  simp only [a_sq, b_sq, a_cube]
  ring

-- The two wide vertices coincide with the bottom corners of the outer triangle.
-- The two narrow vertices are convex combinations on the sloping edges.
private theorem projection_containment : ∃ θ φ : ℝ,
    (innerMap θ φ) '' tetrahedron ⊆ (fun p => Mproj 0 (π / 2) *ᵥ p) '' tetrahedron := by
  obtain ⟨θ, φ, hsθ, hcθ, hsφ, hcφ⟩ := inner_angles
  obtain ⟨hA, hB, hC, hD⟩ := inner_vertex_projections θ φ hsθ hcθ hsφ hcφ
  let Q := (fun p => Mproj 0 (π / 2) *ᵥ p) '' tetrahedron
  have hQ : Convex ℝ Q :=
    (tetrahedron_eq ▸ convex_convexHull ℝ vertices).linear_image (Mproj 0 (π / 2)).mulVecLin
  have outerA : (![0, 1] : Fin 2 → ℝ) ∈ Q := ⟨A, A_mem, outer_projection A⟩
  have outerB : (![b / 2, -1 / 2] : Fin 2 → ℝ) ∈ Q := ⟨B, B_mem, outer_projection B⟩
  have outerC : (![-b / 2, -1 / 2] : Fin 2 → ℝ) ∈ Q :=
    ⟨C, tetrahedron_eq ▸ subset_convexHull ℝ vertices (by simp), outer_projection C⟩
  have hlo : 0 ≤ edgeWeight := by
    unfold edgeWeight
    nlinarith [a_sq, sq_nonneg (a - 3 / 2)]
  have hhi : 0 ≤ 1 - edgeWeight := by
    unfold edgeWeight
    linarith [one_le_a]
  have edge (u : Fin 2 → ℝ) (hu : u ∈ Q) :
      (1 - edgeWeight) • (![0, 1] : Fin 2 → ℝ) + edgeWeight • u ∈ Q :=
    hQ outerA hu hhi hlo (by ring)
  refine ⟨θ, φ, ?_⟩
  change (innerMap θ φ) '' tetrahedron ⊆ Q
  have himage : (innerMap θ φ) '' tetrahedron = convexHull ℝ ((innerMap θ φ) '' vertices) := by
    rw [tetrahedron_eq, (innerMap θ φ).image_convexHull]
  rw [himage]
  apply convexHull_min _ hQ
  rintro _ ⟨p, hp, rfl⟩
  simp only [vertices, mem_insert_iff, mem_singleton_iff] at hp
  obtain rfl | rfl | rfl | rfl := hp
  · have e : innerMap θ φ A =
        (1 - edgeWeight) • (![0, 1] : Fin 2 → ℝ) + edgeWeight • ![-b / 2, -1 / 2] := by
      rw [innerMap_apply, hA]
      ext i
      fin_cases i
      · change k * (-((2 - a) / 4) + 0) = (1 - edgeWeight) * 0 + edgeWeight * (-b / 2)
        rw [add_zero, mul_neg, narrow_side]
        ring
      · change k * (a * b / 4 + shift) = (1 - edgeWeight) * 1 + edgeWeight * (-1 / 2)
        rw [mul_one, top_height]
    rw [e]
    exact edge _ outerC
  · have e : innerMap θ φ B = ![b / 2, -1 / 2] := by
      rw [innerMap_apply, hB]
      ext i
      fin_cases i
      · change k * ((2 + a) / 4 + 0) = b / 2
        rw [add_zero, wide_side]
      · exact bottom_height
    exact e ▸ outerB
  · have e : innerMap θ φ C = ![-b / 2, -1 / 2] := by
      rw [innerMap_apply, hC]
      ext i
      fin_cases i
      · change k * (-((2 + a) / 4) + 0) = -b / 2
        rw [add_zero, mul_neg, wide_side, neg_div]
      · exact bottom_height
    exact e ▸ outerC
  · have e : innerMap θ φ D =
        (1 - edgeWeight) • (![0, 1] : Fin 2 → ℝ) + edgeWeight • ![b / 2, -1 / 2] := by
      rw [innerMap_apply, hD]
      ext i
      fin_cases i
      · change k * ((2 - a) / 4 + 0) = (1 - edgeWeight) * 0 + edgeWeight * (b / 2)
        rw [add_zero, mul_zero, zero_add, narrow_side]
      · change k * (a * b / 4 + shift) = (1 - edgeWeight) * 1 + edgeWeight * (-1 / 2)
        rw [mul_one, top_height]
    rw [e]
    exact edge _ outerB

private theorem witness_admissible : ∃ x : Fin 7 → ℝ, k ∈ admissible x := by
  obtain ⟨θ, φ, h⟩ := projection_containment
  refine ⟨![0, shift, θ, φ, 0, 0, π / 2], ?_, ?_⟩
  · exact div_nonneg (Real.sqrt_nonneg _) (by linarith [one_le_a])
  · change (fun p => k • OMA.S_arxiv_2509_08190.Trans 0 shift (Rot 0 *ᵥ (Mproj θ φ *ᵥ p))) ''
      tetrahedron ⊆ (fun p => Mproj 0 (π / 2) *ᵥ p) '' tetrahedron
    simp only [OMA.S_arxiv_2509_08190.Trans, rot_zero_angle]
    rw [show (fun p => k • ((Mproj θ φ *ᵥ p) + ![0, shift])) = ⇑(innerMap θ φ) from
      funext fun p => (innerMap_apply θ φ p).symm]
    exact h

theorem lower_bound : k ≤ nieuwland tetrahedron := by
  obtain ⟨x, hx⟩ := witness_admissible
  have hb : BddAbove (admissible x) := ⟨56, fun _ hm => admissible_bound x hm⟩
  have hR : BddAbove (Set.range (mu tetrahedron)) :=
    ⟨56, fun _ ⟨y, hy⟩ => hy ▸ mu_bound y⟩
  exact (le_csSup hb hx).trans (le_csSup hR (Set.mem_range_self x))

end

end TetrahedronPassage

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_08190.main :=
  TetrahedronPassage.lower_bound
