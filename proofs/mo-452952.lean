import OMAStatements.S_mo_452952

open OMA.S_mo_452952

private def flipCoordinates (x : E3) : E3 :=
  WithLp.toLp 2 ![x 2, -x 1, x 0]

private theorem flipCoordinates_involutive : Function.Involutive flipCoordinates := by
  intro x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flipCoordinates]

/-- A half-turn about the line spanned by `(1, 0, 1)`. -/
private noncomputable def halfTurn : E3 ≃ᵢ E3 where
  toFun := flipCoordinates
  invFun := flipCoordinates
  left_inv := flipCoordinates_involutive
  right_inv := flipCoordinates_involutive
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    change Real.sqrt ((x 2 - y 2) ^ 2 + (-x 1 - -y 1) ^ 2 + (x 0 - y 0) ^ 2) =
      Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)
    congr 1
    ring

private theorem mem_base_iff_bounds {x : E3} : x ∈ squareFace 0 ↔
    0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  change (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x 0 = t ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ↔ _
  constructor
  · rintro ⟨t, hlo, hhi, hx, hy, hzlo, hzhi⟩
    rw [hx]
    exact ⟨hlo, hhi, hy, hzlo, hzhi⟩
  · rintro ⟨hlo, hhi, hy, hzlo, hzhi⟩
    exact ⟨x 0, hlo, hhi, rfl, hy, hzlo, hzhi⟩

private theorem halfTurn_base : halfTurn '' squareFace 0 = squareFace 0 := by
  change flipCoordinates '' squareFace 0 = squareFace 0
  rw [flipCoordinates_involutive.image_eq_preimage_symm]
  ext x
  simp only [Set.mem_preimage, mem_base_iff_bounds]
  change (0 ≤ x 2 ∧ x 2 ≤ 1 ∧ -x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ↔ _
  simp only [neg_eq_zero]
  tauto

private theorem height_nonneg {x : E3} (hx : x ∈ standardPrism) : 0 ≤ x 1 := by
  rcases hx with ⟨_, _, w, _, _, hw, _, _, hy, _, _⟩
  rw [hy]
  positivity

private theorem mem_base_iff_prism {x : E3} :
    x ∈ squareFace 0 ↔ x ∈ standardPrism ∧ x 1 = 0 := by
  rw [mem_base_iff_bounds]
  constructor
  · rintro ⟨hlo, hhi, hy, hzlo, hzhi⟩
    refine ⟨⟨1 - x 0, x 0, 0, sub_nonneg.mpr hhi, hlo, le_rfl, ?_, ?_, ?_, hzlo, hzhi⟩, hy⟩
    · ring
    · ring
    · simpa using hy
  · rintro ⟨⟨u, v, w, hu, hv, hw, hsum, hx, hy, hzlo, hzhi⟩, hzero⟩
    have h : 0 < Real.sqrt 3 / 2 := by positivity
    have hwzero : w = 0 := (mul_eq_zero.mp (hy.symm.trans hzero)).resolve_left h.ne'
    exact ⟨by linarith, by linarith, hzero, hzlo, hzhi⟩

private theorem prism_inter_halfTurn :
    standardPrism ∩ halfTurn '' standardPrism = squareFace 0 := by
  ext x
  change x ∈ standardPrism ∧ x ∈ flipCoordinates '' standardPrism ↔ _
  rw [flipCoordinates_involutive.image_eq_preimage_symm]
  change x ∈ standardPrism ∧ flipCoordinates x ∈ standardPrism ↔ _
  constructor
  · rintro ⟨hx, hflip⟩
    have hy := height_nonneg hx
    have hyflip := height_nonneg hflip
    change 0 ≤ -x 1 at hyflip
    exact mem_base_iff_prism.mpr ⟨hx, by linarith⟩
  · intro hx
    refine ⟨(mem_base_iff_prism.mp hx).1, (mem_base_iff_prism.mp ?_).1⟩
    change halfTurn x ∈ squareFace 0
    rw [← halfTurn_base]
    exact ⟨x, hx, rfl⟩

private theorem refl_halfTurn_nice : IntersectNicely (IsometryEquiv.refl E3) halfTurn := by
  refine ⟨⟨0, 0, ?_, ?_⟩, ?_⟩
  · change id '' standardPrism ∩ halfTurn '' standardPrism = id '' squareFace 0
    simpa only [Set.image_id] using prism_inter_halfTurn
  · change id '' squareFace 0 = halfTurn '' squareFace 0
    simpa only [Set.image_id] using halfTurn_base.symm
  · let e : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    change inner ℝ (e - 0) (flipCoordinates e - flipCoordinates 0) = 0
    rw [sub_zero, EuclideanSpace.inner_single_left]
    change (starRingEnd ℝ) 1 * (e 0 - (0 : E3) 0) = 0
    simp [e, show (0 : Fin 3) ≠ 2 by decide]

private theorem halfTurn_refl_nice : IntersectNicely halfTurn (IsometryEquiv.refl E3) := by
  obtain ⟨⟨i, j, hinter, hface⟩, horth⟩ := refl_halfTurn_nice
  refine ⟨⟨j, i, ?_, hface.symm⟩, ?_⟩
  · rw [Set.inter_comm, hinter, hface]
  · rwa [real_inner_comm]

theorem OMA.solution : type_of% @OMA.S_mo_452952.main := by
  let g (j : ZMod 2) := if j = 0 then IsometryEquiv.refl E3 else halfTurn
  refine ⟨2, by decide, g, ?_, ?_⟩
  · intro j
    have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) + 1 = 0 := by decide
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    rcases h j with rfl | rfl
    · simpa only [g, h01, if_pos rfl, if_neg hne] using refl_halfTurn_nice
    · simpa only [g, h10, if_pos rfl, if_neg hne] using halfTurn_refl_nice
  · intro j k hjk _
    have h := ZMod.val_lt (j - k)
    omega
