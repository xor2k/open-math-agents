import OMAStatements.S_mo_220137

open OMA.S_mo_220137 MeasureTheory Set

private abbrev unitSet : Set ℝ := Icc 0 1
private noncomputable abbrev leftHalf : Set ℝ := Icc 0 (1 / 2)

private noncomputable def length (A : Set ℝ) : ℝ := volume.real A

-- Below half the total length, the score is ordinary Lebesgue length.
-- Above half, the length inside the left half can reverse the ordering by total length.
private noncomputable def score (A : Set ℝ) : ℝ :=
  max (min (length A) (1 / 2)) (length A + length (A ∩ leftHalf) - 1 / 2)

private theorem length_Icc (a b : ℝ) (hab : a ≤ b) : length (Icc a b) = b - a := by
  simp [length, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem length_unit : length unitSet = 1 := by
  rw [length_Icc 0 1 zero_le_one, sub_zero]

private theorem volume_ne_top_of_subset_unit {A : Set ℝ} (hA : A ⊆ unitSet) : volume A ≠ ⊤ :=
  measure_ne_top_of_subset hA (by simp [Real.volume_Icc])

private theorem length_mono {A B : Set ℝ} (h : A ⊆ B) (hB : B ⊆ unitSet) :
    length A ≤ length B :=
  measureReal_mono h (volume_ne_top_of_subset_unit hB)

private theorem length_additive : Additive length := by
  intro A B hA hB hd
  exact measureReal_union hd hB.1 (volume_ne_top_of_subset_unit hA.2)
    (volume_ne_top_of_subset_unit hB.2)

private theorem length_sdiff {A B : Set ℝ} (h : A ⊆ B) (hA : MeasurableSet A) (hB : B ⊆ unitSet) :
    length (B \ A) = length B - length A :=
  measureReal_sdiff h hA (volume_ne_top_of_subset_unit hB)

private theorem left_subset_unit : leftHalf ⊆ unitSet :=
  Icc_subset_Icc le_rfl (by norm_num)

private theorem length_inter_left_le (A : Set ℝ) : length (A ∩ leftHalf) ≤ 1 / 2 := by
  calc
    length (A ∩ leftHalf) ≤ length leftHalf := length_mono inter_subset_right left_subset_unit
    _ = 1 / 2 := by rw [length_Icc 0 _ (by norm_num), sub_zero]

private theorem score_le_length (A : Set ℝ) : score A ≤ length A := by
  exact max_le (min_le_left _ _) (by linarith [length_inter_left_le A])

private theorem score_of_small {A : Set ℝ} (hA : length A ≤ 1 / 2) : score A = length A := by
  exact le_antisymm (score_le_length A) (by
    unfold score
    rw [min_eq_left hA]
    exact le_max_left _ _)

private theorem score_lt_of_length_lt {A B : Set ℝ} (h : length A < length B)
    (hs : length A + length B ≤ 1) : score A < score B := by
  have hA : length A < 1 / 2 := by linarith
  rw [score_of_small hA.le]
  exact (lt_min h hA).trans_le (le_max_left _ _)

private theorem score_mono {A B : Set ℝ} (h : A ⊆ B) (hB : B ⊆ unitSet) : score A ≤ score B := by
  have hLength := length_mono h hB
  have hLeft := length_mono (inter_subset_inter_left leftHalf h)
    (inter_subset_right.trans left_subset_unit)
  exact max_le_max (min_le_min hLength le_rfl) (by linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro conjecture
  have hNull (A : Set ℝ) (_ : Adm A) (hA : volume A = 0) : score A = 0 := by
    have hLength : length A = 0 := by simp [length, Measure.real, hA]
    rw [score_of_small (by rw [hLength]; norm_num), hLength]
  have hOne : score unitSet = 1 := by
    rw [score, inter_eq_right.mpr left_subset_unit, length_unit, length_Icc 0 _ (by norm_num)]
    norm_num
  have hWitness : ∃ g : Set ℝ → ℝ, Additive g ∧
      (∀ A, Adm A → score A = 0 → g A = 0) ∧
      (∀ A, Adm A → score A = 1 → g A = 1) ∧
      (∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C →
        score (C \ B) = score (B \ A) → g B = (g C + g A) / 2) := by
    refine ⟨length, length_additive, ?_, ?_, ?_⟩
    · intro A _ hA
      have hSmall : length A ≤ 1 / 2 := by
        by_contra! hLarge
        have hLower : min (length A) (1 / 2) ≤ score A := le_max_left _ _
        rw [min_eq_right hLarge.le, hA] at hLower
        norm_num at hLower
      exact (score_of_small hSmall).symm.trans hA
    · intro A hA h
      have hLower := score_le_length A
      have hUpper := length_mono hA.2 (Subset.rfl : unitSet ⊆ unitSet)
      rw [length_unit] at hUpper
      linarith
    · intro A B C hA hB hC hAB hBC h
      have hCB := length_sdiff hBC hB.1 hC.2
      have hBA := length_sdiff hAB hA.1 hB.2
      have hUpper := length_mono hC.2 (Subset.rfl : unitSet ⊆ unitSet)
      rw [length_unit] at hUpper
      have hNonneg : 0 ≤ length A := measureReal_nonneg
      have hSum : length (C \ B) + length (B \ A) ≤ 1 := by linarith
      have hEq : length (C \ B) = length (B \ A) := by
        rcases lt_trichotomy (length (C \ B)) (length (B \ A)) with hlt | heq | hgt
        · exact ((score_lt_of_length_lt hlt hSum).ne h).elim
        · exact heq
        · exact ((score_lt_of_length_lt hgt (by linarith)).ne h.symm).elim
      linarith
  obtain ⟨ν, hν, φ, hφ, hRep⟩ :=
    conjecture score hNull (fun _ _ _ hB h => score_mono h hB.2) hOne hWitness
  let U := Icc (0 : ℝ) (5 / 8)
  let V := Icc (1 / 4 : ℝ) 1
  have hU : Adm U := ⟨measurableSet_Icc, Icc_subset_Icc le_rfl (by norm_num)⟩
  have hV : Adm V := ⟨measurableSet_Icc, Icc_subset_Icc (by norm_num) le_rfl⟩
  have hLengthU : length U = 5 / 8 := by
    dsimp [U]
    rw [length_Icc 0 _ (by norm_num), sub_zero]
  have hLengthV : length V = 3 / 4 := by
    dsimp [V]
    rw [length_Icc _ 1 (by norm_num)]
    norm_num
  have hUL : U ∩ leftHalf = leftHalf := inter_eq_right.mpr (Icc_subset_Icc le_rfl (by norm_num))
  have hVL : V ∩ leftHalf = Icc (1 / 4 : ℝ) (1 / 2) := by
    dsimp [V, leftHalf]
    rw [Icc_inter_Icc, sup_eq_left.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4),
      inf_eq_right.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hScores : score V < score U := by
    unfold score
    rw [hLengthU, hLengthV, hUL, hVL, length_Icc 0 _ (by norm_num),
      length_Icc (1 / 4) _ (by norm_num)]
    norm_num [max_def, min_def]
  have hCompl {A : Set ℝ} (hA : Adm A) : Adm (unitSet \ A) :=
    ⟨measurableSet_Icc.diff hA.1, sdiff_subset⟩
  have hComplScore {A : Set ℝ} (hA : Adm A) (hLarge : 1 / 2 ≤ length A) :
      score (unitSet \ A) = 1 - length A := by
    have h := length_sdiff hA.2 hA.1 (Subset.rfl : unitSet ⊆ unitSet)
    rw [length_unit] at h
    rw [score_of_small (by linarith), h]
  have hComplScores : score (unitSet \ V) < score (unitSet \ U) := by
    rw [hComplScore hU (by rw [hLengthU]; norm_num),
      hComplScore hV (by rw [hLengthV]; norm_num), hLengthU, hLengthV]
    norm_num
  -- The two strict comparisons contradict the common total of an additive function.
  have hOrder {A B : Set ℝ} (hA : Adm A) (hB : Adm B) (h : score A < score B) :
      ν A < ν B := by
    apply lt_of_not_ge
    intro hBA
    rw [hRep A hA, hRep B hB] at h
    exact h.not_ge (hφ.monotone hBA)
  have hTotal {A : Set ℝ} (hA : Adm A) : ν unitSet = ν A + ν (unitSet \ A) := by
    simpa only [union_sdiff_cancel hA.2] using
      hν A (unitSet \ A) hA (hCompl hA) disjoint_sdiff_right
  linarith [hTotal hU, hTotal hV, hOrder hV hU hScores,
    hOrder (hCompl hV) (hCompl hU) hComplScores]
