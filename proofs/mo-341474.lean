import OMAStatements.S_mo_341474

open OMA.S_mo_341474
open EuclideanGeometry

namespace OMA.Mo341474

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma right_inner (A C B : Plane) (h : ∠ A C B = Real.pi / 2) :
    inner ℝ (A - C) (B - C) = 0 := by
  change InnerProductGeometry.angle (A - C) (B - C) = Real.pi / 2 at h
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A - C) (B - C)).mpr h

lemma acute_inner (X Y Z : Plane) (h : 0 < inner ℝ (X - Y) (Z - Y)) :
    ∠ X Y Z < Real.pi / 2 := by
  change InnerProductGeometry.angle (X - Y) (Z - Y) < Real.pi / 2
  first
  | exact (InnerProductGeometry.inner_pos_iff_angle_lt_pi_div_two _ _).mp h
  | exact (InnerProductGeometry.angle_lt_pi_div_two_iff_inner_pos _ _).mpr h
  | have hx : X - Y ≠ 0 := by
      intro hx
      simp [hx] at h
    have hz : Z - Y ≠ 0 := by
      intro hz
      simp [hz] at h
    have hc : 0 < Real.cos (InnerProductGeometry.angle (X - Y) (Z - Y)) := by
      rw [InnerProductGeometry.cos_angle]
      exact div_pos h (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hz))
    by_contra! hle
    have hp : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have ha : InnerProductGeometry.angle (X - Y) (Z - Y) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hh := Real.strictAntiOn_cos.antitoneOn hp ha hle
    rw [Real.cos_pi_div_two] at hh
    exact (not_lt_of_ge hh) hc

lemma obtuse_inner (X Y Z : Plane) (h : inner ℝ (X - Y) (Z - Y) < 0) :
    Real.pi / 2 < ∠ X Y Z := by
  change Real.pi / 2 < InnerProductGeometry.angle (X - Y) (Z - Y)
  first
  | exact (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle _ _).mp h
  | exact (InnerProductGeometry.pi_div_two_lt_angle_iff_inner_neg _ _).mpr h
  | have hx : X - Y ≠ 0 := by
      intro hx
      simp [hx] at h
    have hz : Z - Y ≠ 0 := by
      intro hz
      simp [hz] at h
    have hc : Real.cos (InnerProductGeometry.angle (X - Y) (Z - Y)) < 0 := by
      rw [InnerProductGeometry.cos_angle]
      exact div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hz))
    by_contra! hle
    have hp : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have ha : InnerProductGeometry.angle (X - Y) (Z - Y) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hh := Real.strictAntiOn_cos.antitoneOn ha hp hle
    rw [Real.cos_pi_div_two] at hh
    exact (not_lt_of_ge hh) hc

lemma midpoint_vectors (A B C : Plane) :
    midpoint ℝ A B - C = (1 / 2 : ℝ) • ((A - C) + (B - C)) := by
  rw [midpoint_eq_smul_add]
  norm_num
  module

lemma half_triangle (A B C : Plane) (hA : A ≠ C)
    (h : inner ℝ (A - C) (B - C) = 0) :
    dist (midpoint ℝ A B) A = dist (midpoint ℝ A B) C ∧
    (inner ℝ (A - C) (A - C) < inner ℝ (B - C) (B - C) →
      IsAcute A (midpoint ℝ A B) C) ∧
    (inner ℝ (B - C) (B - C) < inner ℝ (A - C) (A - C) →
      IsObtuse A (midpoint ℝ A B) C) := by
  let M := midpoint ℝ A B
  let u := A - C
  let v := B - C
  change inner ℝ u v = 0 at h
  have ht : inner ℝ v u = 0 := by simpa only [real_inner_comm] using h
  have hMC : M - C = (1 / 2 : ℝ) • (u + v) := midpoint_vectors A B C
  have hMA : M - A = (1 / 2 : ℝ) • (v - u) := by
    calc
      M - A = (M - C) - u := by dsimp [u]; abel
      _ = _ := by rw [hMC]; module
  have hAM : A - M = (1 / 2 : ℝ) • (u - v) := by
    calc
      A - M = -(M - A) := by abel
      _ = _ := by rw [hMA]; module
  have hCM : C - M = (-1 / 2 : ℝ) • (u + v) := by
    calc
      C - M = -(M - C) := by abel
      _ = _ := by rw [hMC]; module
  have hCA : C - A = -u := by dsimp [u]; abel
  have hu : 0 < inner ℝ u u := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA))
  have hM : inner ℝ (A - M) (C - M) =
      (inner ℝ v v - inner ℝ u u) / 4 := by
    rw [hAM, hCM]
    simp only [real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_add_right, h, ht]
    ring
  change dist M A = dist M C ∧
    (inner ℝ u u < inner ℝ v v → IsAcute A M C) ∧
    (inner ℝ v v < inner ℝ u u → IsObtuse A M C)
  refine ⟨?_, ?_, ?_⟩
  · have hs : inner ℝ (M - A) (M - A) = inner ℝ (M - C) (M - C) := by
      rw [hMA, hMC]
      simp only [real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h, ht]
      ring
    simp only [real_inner_self_eq_norm_sq] at hs
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  · intro hlt
    refine ⟨acute_inner M A C ?_, acute_inner A M C ?_, acute_inner A C M ?_⟩
    · rw [hMA, hCA]
      simp only [real_inner_smul_left, inner_neg_right, inner_sub_left, ht, zero_sub]
      linarith
    · rw [hM]
      linarith
    · change 0 < inner ℝ u (M - C)
      rw [hMC]
      simp only [real_inner_smul_right, inner_add_right, h, add_zero]
      linarith
  · intro hlt
    exact Or.inr (Or.inl (obtuse_inner A M C (by rw [hM]; linarith)))

end OMA.Mo341474

theorem OMA.solution : type_of% @OMA.S_mo_341474.main := by
  intro A B C hA hB hright
  have h := OMA.Mo341474.right_inner A C B hright
  have h' : inner ℝ (B - C) (A - C) = 0 := by
    simpa only [real_inner_comm] using h
  obtain ⟨hMA, hacute, hobtuse⟩ := OMA.Mo341474.half_triangle A B C hA h
  obtain ⟨hMB, hbacute, hbobtuse⟩ := OMA.Mo341474.half_triangle B A C hB h'
  have hm : midpoint ℝ B A = midpoint ℝ A B := by
    have h₁ := OMA.Mo341474.midpoint_vectors B A C
    have h₂ := OMA.Mo341474.midpoint_vectors A B C
    rw [add_comm (B - C) (A - C), ← h₂] at h₁
    exact sub_left_inj.mp h₁
  rw [hm] at hMB hbacute hbobtuse
  refine ⟨⟨hMA, hMB⟩, ?_⟩
  intro hne
  have hsq : inner ℝ (A - C) (A - C) ≠ inner ℝ (B - C) (B - C) := by
    intro heq
    apply hne
    rw [dist_comm C A, dist_comm C B, dist_eq_norm, dist_eq_norm]
    simp only [real_inner_self_eq_norm_sq] at heq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  rcases lt_or_gt_of_ne hsq with hlt | hlt
  · exact Or.inl ⟨hacute hlt, hbobtuse hlt⟩
  · exact Or.inr ⟨hobtuse hlt, hbacute hlt⟩
