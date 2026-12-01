import OMAStatements.S_mo_218280

open OMA.S_mo_218280

-- adapted from `fin_sl` in proofs/oeis-a125172.lean
private lemma finite_level (n : ℕ) : {p : DyckWord | p.semilength = n}.Finite := by
  have h : Finite {p : DyckWord // p.semilength = n} := inferInstance
  exact Set.finite_coe_iff.mp h

private noncomputable def diameterBound (ρ : LevelDistance) (n : ℕ) : ℕ :=
  let level := (finite_level n).toFinset
  (level ×ˢ level).sup (fun pair => ρ.dist pair.1 pair.2)

private lemma dist_le_diameterBound (ρ : LevelDistance) {x y : DyckWord}
    (h : x.semilength = y.semilength) : ρ.dist x y ≤ diameterBound ρ x.semilength := by
  let hlevel := finite_level x.semilength
  have hmem : (x, y) ∈ hlevel.toFinset ×ˢ hlevel.toFinset :=
    Finset.mk_mem_product (hlevel.mem_toFinset.mpr rfl) (hlevel.mem_toFinset.mpr h.symm)
  exact Finset.le_sup (f := fun pair => ρ.dist pair.1 pair.2) hmem

private noncomputable def penalty (x : DyckWord) : ℝ :=
  1 / ((depth x : ℝ) + 1)

private lemma penalty_pos (x : DyckWord) : 0 < penalty x := by
  unfold penalty
  positivity

private lemma penalty_le_one (x : DyckWord) : penalty x ≤ 1 := by
  unfold penalty
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

private lemma penalty_lt {y z : DyckWord} (h : depth z < depth y) : penalty y < penalty z := by
  unfold penalty
  have hcast : (depth z : ℝ) < (depth y : ℝ) := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private noncomputable def radius (ρ : LevelDistance) (x : DyckWord) : ℝ :=
  diameterBound ρ x.semilength + penalty x

private lemma radius_pos (ρ : LevelDistance) (x : DyckWord) : 0 < radius ρ x :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (penalty_pos x)

private lemma dist_le_radius (ρ : LevelDistance) {x y : DyckWord}
    (h : x.semilength = y.semilength) : (ρ.dist x y : ℝ) ≤ radius ρ x := by
  have hbound : (ρ.dist x y : ℝ) ≤ diameterBound ρ x.semilength := by
    exact_mod_cast dist_le_diameterBound ρ h
  unfold radius
  linarith [penalty_pos x]

-- Nonzero integer distances dominate the variation of the penalty within a level.
private lemma radius_le_dist_add (ρ : LevelDistance) {x y : DyckWord}
    (h : x.semilength = y.semilength) : radius ρ x ≤ (ρ.dist x y : ℝ) + radius ρ y := by
  by_cases he : x = y
  · subst y
    simp [ρ.self]
  have hdist : (1 : ℝ) ≤ ρ.dist x y := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => he (ρ.eq_of_zero x y h hz))
  unfold radius
  rw [h]
  linarith [penalty_le_one x, penalty_pos y]

private noncomputable def extendedDist (ρ : LevelDistance) (x y : DyckWord) : ℝ :=
  if x.semilength = y.semilength then ρ.dist x y else radius ρ x + radius ρ y

private lemma extendedDist_symm (ρ : LevelDistance) (x y : DyckWord) :
    extendedDist ρ x y = extendedDist ρ y x := by
  by_cases h : x.semilength = y.semilength
  · simp only [extendedDist, if_pos h, if_pos h.symm, Nat.cast_inj]
    exact ρ.symm x y h
  · simp only [extendedDist, if_neg h, if_neg (Ne.symm h), add_comm]

private lemma extendedDist_triangle (ρ : LevelDistance) (x y z : DyckWord) :
    extendedDist ρ x z ≤ extendedDist ρ x y + extendedDist ρ y z := by
  by_cases hxz : x.semilength = z.semilength
  · by_cases hxy : x.semilength = y.semilength
    · have hyz := hxy.symm.trans hxz
      simp only [extendedDist, if_pos hxy, if_pos hyz, if_pos hxz]
      exact_mod_cast ρ.triangle x y z hxy hyz
    · have hyz : y.semilength ≠ z.semilength := fun h => hxy (hxz.trans h.symm)
      simp only [extendedDist, if_pos hxz, if_neg hxy, if_neg hyz]
      linarith [dist_le_radius ρ hxz, radius_pos ρ y, radius_pos ρ z]
  · by_cases hxy : x.semilength = y.semilength
    · have hyz : y.semilength ≠ z.semilength := fun h => hxz (hxy.trans h)
      simp only [extendedDist, if_neg hxz, if_pos hxy, if_neg hyz]
      linarith [radius_le_dist_add ρ hxy]
    · by_cases hyz : y.semilength = z.semilength
      · simp only [extendedDist, if_neg hxz, if_neg hxy, if_pos hyz]
        rw [← ρ.symm z y hyz.symm]
        linarith [radius_le_dist_add ρ hyz.symm]
      · simp only [extendedDist, if_neg hxz, if_neg hxy, if_neg hyz]
        linarith [radius_pos ρ y]

private lemma extendedDist_depth (ρ : LevelDistance) {x y z : DyckWord}
    (hxy : x.semilength ≠ y.semilength) (hyz : y.semilength = z.semilength)
    (hdepth : depth z < depth y) : extendedDist ρ x y < extendedDist ρ x z := by
  have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
  simp only [extendedDist, if_neg hxy, if_neg hxz]
  unfold radius
  rw [hyz]
  linarith [penalty_lt hdepth]

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  refine ⟨extendedDist ρ, ?_, ?_, extendedDist_symm ρ, extendedDist_triangle ρ,
    ?_, fun _ _ _ => extendedDist_depth ρ, ?_⟩
  · intro x y
    unfold extendedDist
    split
    · positivity
    · exact add_nonneg (radius_pos ρ x).le (radius_pos ρ y).le
  · intro x y
    constructor
    · intro hz
      by_cases h : x.semilength = y.semilength
      · have hzero : ρ.dist x y = 0 := by simpa [extendedDist, h] using hz
        exact ρ.eq_of_zero x y h hzero
      · rw [extendedDist, if_neg h] at hz
        exact ((add_pos (radius_pos ρ x) (radius_pos ρ y)).ne' hz).elim
    · rintro rfl
      simp [extendedDist, ρ.self]
  · intro x y h
    simp [extendedDist, h]
  · exact extendedDist_depth ρ (by decide) (by decide) (by decide)
