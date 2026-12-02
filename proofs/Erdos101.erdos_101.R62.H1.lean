import OMAReductions.R_Erdos101_erdos_101_R62
import Mathlib

/-! Barycentric coordinates give the incenter and its signed area identities.
Distances along affine line maps give the side ratio and harmonic division. -/

open scoped EuclideanGeometry

private theorem lineMap_coord (P Q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap P Q t i = (1 - t) * P i + t * Q i := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem dist_sq_coords (P Q : ℝ²) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private theorem weighted_lineMap_coord (P Q R : ℝ²) (u v w : ℝ)
    (hvw : v + w ≠ 0) (hs : u + v + w ≠ 0) (i : Fin 2) :
    AffineMap.lineMap P (AffineMap.lineMap Q R (w / (v + w)))
        ((v + w) / (u + v + w)) i =
      (u * P i + v * Q i + w * R i) / (u + v + w) := by
  simp only [lineMap_coord]
  field_simp [hvw, hs]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro S B _ A B₀ C hdet a b c D_A D_B D_C I I_A
  have habc : a < b + c := by
    have hn : ¬ Wbtw ℝ B₀ A C := by
      intro hw
      obtain ⟨t, _, ht⟩ := hw
      apply hdet
      rw [← ht]
      simp only [lineMap_coord]
      ring
    change dist B₀ C < dist C A + dist A B₀
    rw [dist_comm C A, dist_comm A B₀, add_comm]
    exact dist_lt_dist_add_dist_iff.mpr hn
  have ha : 0 < a := by
    apply dist_pos.mpr
    rintro rfl
    exact hdet (by ring)
  have hb : 0 ≤ b := dist_nonneg
  have hc : 0 ≤ c := dist_nonneg
  have hbc : 0 < b + c := ha.trans habc
  have hca : 0 < c + a := add_pos_of_nonneg_of_pos hc ha
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have hp : 0 < a + b + c := add_pos_of_pos_of_nonneg hab hc
  have hD (i : Fin 2) :
      D_A i - A i = (b * (B₀ i - A i) + c * (C i - A i)) / (b + c) := by
    dsimp only [D_A]
    rw [lineMap_coord]
    field_simp [hbc.ne']
    ring
  have hI (i : Fin 2) : I i = (a * A i + b * B₀ i + c * C i) / (a + b + c) :=
    weighted_lineMap_coord A B₀ C a b c hbc.ne' hp.ne' i
  have hIB : I = AffineMap.lineMap B₀ D_B ((c + a) / (a + b + c)) := by
    have hsum : b + c + a = a + b + c := by ring
    apply PiLp.ext
    intro i
    have h := weighted_lineMap_coord B₀ C A b c a hca.ne'
      (by simpa only [hsum] using hp.ne') i
    rw [hsum] at h
    rw [hI, h]
    ring
  have hIC : I = AffineMap.lineMap C D_C ((a + b) / (a + b + c)) := by
    have hsum : c + a + b = a + b + c := by ring
    apply PiLp.ext
    intro i
    have h := weighted_lineMap_coord C A B₀ c a b hab.ne'
      (by simpa only [hsum] using hp.ne') i
    rw [hsum] at h
    rw [hI, h]
    ring
  refine ⟨habc, ?_, ?_, hIB, hIC, ?_, ?_, ?_, ?_, ?_⟩
  · have hComplement : 1 - c / (b + c) = b / (b + c) := by
      field_simp [hbc.ne']
      ring
    dsimp only [D_A]
    simp only [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs,
      hComplement, abs_of_nonneg (div_nonneg hc hbc.le), abs_of_nonneg (div_nonneg hb hbc.le)]
    ring
  · have hb_sq : (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 = b ^ 2 := (dist_sq_coords C A).symm
    have hc_sq : (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 = c ^ 2 := by
      simpa only [c, dist_comm A B₀] using (dist_sq_coords B₀ A).symm
    simp only [hD]
    field_simp [hbc.ne']
    linear_combination b ^ 2 * hc_sq - c ^ 2 * hb_sq
  · simp only [hI]
    field_simp [hp.ne']
    ring
  · simp only [hI]
    field_simp [hp.ne']
    ring
  · simp only [hI]
    field_simp [hp.ne']
    ring
  · let t := (b + c) / (a + b + c)
    let u := (b + c) / (b + c - a)
    have hden : 0 < b + c - a := sub_pos.mpr habc
    have ht : 0 ≤ t := div_nonneg hbc.le hp.le
    have ht1 : t ≤ 1 := (div_le_one hp).mpr (by linarith only [ha])
    have hu1 : 1 ≤ u := (one_le_div hden).mpr (sub_le_self _ ha.le)
    have hu : 0 ≤ u := zero_le_one.trans hu1
    change dist A (AffineMap.lineMap A D_A t) * dist D_A (AffineMap.lineMap A D_A u) =
      dist (AffineMap.lineMap A D_A t) D_A * dist A (AffineMap.lineMap A D_A u)
    simp only [dist_left_lineMap, dist_right_lineMap, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg ht, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr ht1),
      abs_of_nonpos (sub_nonpos.mpr hu1)]
    dsimp only [t, u]
    field_simp [hp.ne', hden.ne']
    ring
  · intro L₁ _ L₂ _ L₃ _ hA hD_A hB₀ hD_B hC hD_C
    refine ⟨AffineMap.lineMap_mem _ hA hD_A, ?_, ?_, AffineMap.lineMap_mem _ hA hD_A⟩
    · rw [hIB]
      exact AffineMap.lineMap_mem _ hB₀ hD_B
    · rw [hIC]
      exact AffineMap.lineMap_mem _ hC hD_C
