import OMAStatements.S_mo_198847

open OMA.S_mo_198847
open Set

noncomputable section

private def xyz (x y z : ℝ) : E3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp] private lemma xyz_zero (x y z : ℝ) : xyz x y z 0 = x := rfl
@[simp] private lemma xyz_one (x y z : ℝ) : xyz x y z 1 = y := rfl
@[simp] private lemma xyz_two (x y z : ℝ) : xyz x y z 2 = z := rfl

private lemma norm_sq_three (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private def cylinder (ε a b h : ℝ) : Set E3 :=
  {p | (p 0 - a) ^ 2 + (p 1 - b) ^ 2 ≤ 1 ∧ |p 2 - h| ≤ ε}

private lemma cylinder_isThinCoin (ε a b h : ℝ) : IsThinCoin ε (cylinder ε a b h) := by
  let c := xyz a b h
  refine ⟨fun p => p + c, isometry_add_right c, ?_⟩
  ext p
  constructor
  · intro hp
    refine ⟨p - c, ?_, sub_add_cancel p c⟩
    simpa [stdThinCoin, cylinder, PiLp.sub_apply, c] using hp
  · rintro ⟨q, hq, rfl⟩
    simpa [stdThinCoin, cylinder, PiLp.add_apply, c] using hq

private lemma interior_coord_level (i : Fin 3) (a : ℝ) :
    interior {p : E3 | p i = a} = ∅ := by
  let s : Set E3 := interior {p : E3 | p i = a}
  have hopen : IsOpen ((fun p : E3 => p i) '' s) :=
    PiLp.isOpenMap_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i _ isOpen_interior
  have hsub : (fun p : E3 => p i) '' s ⊆ {a} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (interior_subset (s := {p : E3 | p i = a}) hp : p i = a)
  have h := interior_maximal hsub hopen
  rw [interior_singleton] at h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact h ⟨p, hp, rfl⟩

private lemma disjoint_interiors_of_coord {S T : Set E3} {i : Fin 3} {a : ℝ}
    (h : S ∩ T ⊆ {p | p i = a}) : Disjoint (interior S) (interior T) := by
  rw [disjoint_iff_inter_eq_empty, ← interior_inter, ← Set.subset_empty_iff]
  simpa only [interior_coord_level] using interior_mono h

private def centerX : Fin 3 → ℝ := ![0, 2, 1]
private def centerY : Fin 3 → ℝ := ![0, 0, Real.sqrt 3]

private lemma centers_sq_dist {i j : Fin 3} (h : i ≠ j) :
    (centerX i - centerX j) ^ 2 + (centerY i - centerY j) ^ 2 = 4 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp_all [centerX, centerY] <;> nlinarith

private def signed (r : ℝ) : Fin 2 → ℝ := ![-r, r]

/-- Two aligned layers of cylinders over the vertices of a side-two equilateral triangle. -/
private lemma thin_arrangement (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Fin 6 → Set E3, (∀ i, IsThinCoin ε (C i)) ∧
      ∀ i j, i ≠ j → (C i ∩ C j).Nonempty ∧ Disjoint (interior (C i)) (interior (C j)) := by
  let e : Fin 6 ≃ Fin 3 × Fin 2 := (finProdFinEquiv (m := 3) (n := 2)).symm
  let C (k : Fin 3 × Fin 2) := cylinder ε (centerX k.1) (centerY k.1) (signed ε k.2)
  refine ⟨fun i => C (e i), fun i => cylinder_isThinCoin .., ?_⟩
  suffices ∀ i j : Fin 3 × Fin 2, i ≠ j →
      (C i ∩ C j).Nonempty ∧ Disjoint (interior (C i)) (interior (C j)) from
    fun i j hij => this (e i) (e j) (fun h => hij (e.injective h))
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  have hdist : (centerX i - centerX j) ^ 2 + (centerY i - centerY j) ^ 2 ≤ 4 := by
    by_cases h : i = j
    · simp [h]
    · exact (centers_sq_dist h).le
  have hheight (m : Fin 2) : |0 - signed ε m| ≤ ε := by
    fin_cases m <;> simp [signed, abs_of_nonneg hε.le]
  constructor
  · refine ⟨xyz ((centerX i + centerX j) / 2) ((centerY i + centerY j) / 2) 0, ?_, ?_⟩
    · exact ⟨by simp only [xyz_zero, xyz_one]; nlinarith only [hdist], hheight k⟩
    · exact ⟨by simp only [xyz_zero, xyz_one]; nlinarith only [hdist], hheight l⟩
  · by_cases h : i = j
    · subst j
      have hkl : k ≠ l := fun hkl => hij (by rw [hkl])
      apply disjoint_interiors_of_coord (i := 2) (a := 0)
      rintro p ⟨hp, hq⟩
      have hk := abs_le.mp hp.2
      have hl := abs_le.mp hq.2
      change p 2 = 0
      fin_cases k <;> fin_cases l <;> simp_all [signed] <;> linarith
    · apply disjoint_interiors_of_coord (i := 0) (a := (centerX i + centerX j) / 2)
      rintro p ⟨hp, hq⟩
      have hdist' := centers_sq_dist h
      change p 0 = (centerX i + centerX j) / 2
      have hsq : (p 0 - (centerX i + centerX j) / 2) ^ 2 ≤ 0 := by
        nlinarith only [hp.1, hq.1, hdist', sq_nonneg (p 1 - (centerY i + centerY j) / 2)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_two (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def diskPlane : E2 →ₗᵢ[ℝ] E3 where
  toFun p := xyz (p 0) (p 1) 0
  map_add' p q := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [norm_sq_three, norm_sq_two])

private def unitDisk : Set E2 := Metric.closedBall 0 1

private lemma mem_unitDisk (p : E2) : p ∈ unitDisk ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right, ← norm_sq_two]
  rw [← sq_le_sq₀ (norm_nonneg p) zero_le_one, one_pow]

private lemma stdDisk_eq_image : stdDisk = diskPlane.toAffineIsometry '' unitDisk := by
  ext p
  constructor
  · intro hp
    let q : E2 := WithLp.toLp 2 ![p 0, p 1]
    refine ⟨q, (mem_unitDisk q).2 hp.1, ?_⟩
    change xyz (p 0) (p 1) 0 = p
    have hz := hp.2
    ext i
    fin_cases i <;> simp [hz]
  · rintro ⟨q, hq, rfl⟩
    change (xyz (q 0) (q 1) 0) ∈ stdDisk
    exact ⟨(mem_unitDisk q).1 hq, rfl⟩

private lemma intrinsicInterior_unitDisk :
    intrinsicInterior ℝ unitDisk = Metric.ball 0 1 := by
  have hspan : affineSpan ℝ unitDisk = ⊤ := by
    have hball : (Metric.ball (0 : E2) 1).Nonempty :=
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact top_unique ((Metric.isOpen_ball.affineSpan_eq_top hball).symm ▸
      affineSpan_mono ℝ Metric.ball_subset_closedBall)
  let _ : Nonempty (affineSpan ℝ unitDisk) :=
    ⟨⟨0, subset_affineSpan ℝ unitDisk (Metric.mem_closedBall_self zero_le_one)⟩⟩
  let e := (AffineIsometryEquiv.ofTop (affineSpan ℝ unitDisk) hspan).toHomeomorph
  change e '' interior (e ⁻¹' unitDisk) = _
  rw [e.image_interior, e.image_preimage, unitDisk, interior_closedBall _ one_ne_zero]

private lemma stdDisk_intrinsic_x {p : E3} (hp : p ∈ intrinsicInterior ℝ stdDisk) :
    -1 < p 0 ∧ p 0 < 1 := by
  rw [stdDisk_eq_image, AffineIsometry.intrinsicInterior_image, intrinsicInterior_unitDisk] at hp
  rcases hp with ⟨q, hq, rfl⟩
  have hnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have hcoord := (PiLp.norm_apply_le (p := 2) q 0).trans_lt hnorm
  exact abs_lt.mp hcoord

private def cycleCoords (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight i)

private lemma cycleCoords_apply (i j : Fin 3) (p : E3) :
    cycleCoords i p (j + i) = p j := by
  change p ((Equiv.addRight i).symm (Equiv.addRight i j)) = p j
  rw [Equiv.symm_apply_apply]

private def flatIso (i : Fin 3) (k : Fin 2) : E3 →ᵃⁱ[ℝ] E3 :=
  (cycleCoords i).toLinearIsometry.toAffineIsometry.comp
    (AffineIsometryEquiv.vaddConst ℝ (xyz (signed 1 k) 0 0)).toAffineIsometry

private lemma flatIso_apply (i : Fin 3) (k : Fin 2) (p : E3) (j : Fin 3) :
    flatIso i k p (j + i) = p j + xyz (signed 1 k) 0 0 j := by
  change cycleCoords i (p + xyz (signed 1 k) 0 0) (j + i) = _
  rw [cycleCoords_apply, PiLp.add_apply]

private lemma zero_mem_flatDisk (i : Fin 3) (k : Fin 2) : 0 ∈ flatIso i k '' stdDisk := by
  refine ⟨xyz (-signed 1 k) 0 0, ?_, ?_⟩
  · change (-signed 1 k) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ∧ (0 : ℝ) = 0
    fin_cases k <;> norm_num [signed]
  · suffices xyz (-signed 1 k) 0 0 + xyz (signed 1 k) 0 0 = 0 by
      change cycleCoords i (xyz (-signed 1 k) 0 0 + xyz (signed 1 k) 0 0) = 0
      rw [this, map_zero]
    ext j
    fin_cases j <;> simp [PiLp.add_apply]

private lemma flatDisk_intrinsic_coords {i : Fin 3} {k : Fin 2} {p : E3}
    (hp : p ∈ intrinsicInterior ℝ (flatIso i k '' stdDisk)) :
    p (2 + i) = 0 ∧ 0 < signed 1 k * p i := by
  rw [AffineIsometry.intrinsicInterior_image] at hp
  rcases hp with ⟨q, hq, rfl⟩
  have hz : q 2 = 0 := (intrinsicInterior_subset hq).2
  have hx := flatIso_apply i k q 0
  rw [zero_add, xyz_zero] at hx
  constructor
  · rw [flatIso_apply, xyz_two, hz, zero_add]
  · rw [hx]
    obtain ⟨hlo, hhi⟩ := stdDisk_intrinsic_x hq
    fin_cases k <;> simp [signed] <;> linarith

/-- Two disks with opposite centers in each coordinate plane, with the center axes
    chosen cyclically so that each pair of planes shares a tangent axis. -/
private lemma flat_arrangement :
    ∃ D : Fin 6 → Set E3, (∀ i, IsDiskCoin (D i)) ∧
      ∀ i j, i ≠ j → (D i ∩ D j).Nonempty ∧
        Disjoint (intrinsicInterior ℝ (D i)) (intrinsicInterior ℝ (D j)) := by
  let e : Fin 6 ≃ Fin 3 × Fin 2 := (finProdFinEquiv (m := 3) (n := 2)).symm
  let D (k : Fin 3 × Fin 2) := flatIso k.1 k.2 '' stdDisk
  refine ⟨fun i => D (e i), fun i => ⟨_, (flatIso _ _).isometry, rfl⟩, ?_⟩
  suffices ∀ i j : Fin 3 × Fin 2, i ≠ j →
      (D i ∩ D j).Nonempty ∧ Disjoint (intrinsicInterior ℝ (D i)) (intrinsicInterior ℝ (D j)) from
    fun i j hij => this (e i) (e j) (fun h => hij (e.injective h))
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  refine ⟨⟨0, zero_mem_flatDisk i k, zero_mem_flatDisk j l⟩, Set.disjoint_left.2 ?_⟩
  intro p hp hq
  obtain ⟨hpi, hpk⟩ := flatDisk_intrinsic_coords (i := i) (k := k) hp
  obtain ⟨hqj, hql⟩ := flatDisk_intrinsic_coords (i := j) (k := l) hq
  by_cases h : i = j
  · subst j
    have hkl : k ≠ l := fun hkl => hij (by rw [hkl])
    fin_cases k <;> fin_cases l <;> simp_all [signed] <;> linarith
  · have hc : ∀ a b : Fin 3, a ≠ b → a = 2 + b ∨ b = 2 + a := by decide
    rcases hc i j h with h | h
    · rw [h, hqj, mul_zero] at hpk
      exact lt_irrefl _ hpk
    · rw [h, hpi, mul_zero] at hql
      exact lt_irrefl _ hql

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198847.main) := by
  rintro (h | ⟨ε₀, hε₀, h⟩)
  · exact h flat_arrangement
  · exact h (ε₀ / 2) (by linarith) (by linarith) (thin_arrangement _ (by linarith))

end
