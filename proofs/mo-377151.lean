import OMAStatements.S_mo_377151

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  classical
  intro V T _ _ _ _ _ c I A D P s a hsymm hoff hA hD _ _ _ hdecomp horth hneg
  rcases hD with ⟨r, t, e, hr, he, hD⟩
  let u := s ∪ t
  let E : T → ℝ := fun i => if i ∈ t then e i else 0
  let N : T → ℝ := fun i => if i ∈ s then a i else 0
  let d : T → ℝ := fun i => E i - N i
  have hE : (∑ i ∈ t, e i • c i) = ∑ i ∈ u, E i • c i := by
    calc
      _ = ∑ i ∈ t, E i • c i := by
        exact Finset.sum_congr rfl fun i hi => by simp [E, hi]
      _ = _ := Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [E, hi]
  have hN : (∑ i ∈ s, a i • c i) = ∑ i ∈ u, N i • c i := by
    calc
      _ = ∑ i ∈ s, N i • c i := by
        exact Finset.sum_congr rfl fun i hi => by simp [N, hi]
      _ = _ := Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [N, hi]
  have hP : P = r • A + ∑ i ∈ u, d i • c i := by
    simp only [d, sub_smul, Finset.sum_sub_distrib]
    rw [← hE, ← hN, ← add_sub_assoc, ← hD, hdecomp, add_sub_cancel_right]
  have hout (i : T) (hi : i ∉ s) : 0 ≤ d i := by
    simp only [d, N, if_neg hi, sub_zero, E]
    split_ifs with hit
    · exact he i hit
    · exact le_rfl
  have hsum (i : T) (hi : i ∈ s) : (∑ j ∈ u, d j * I (c j) (c i)) < 0 := by
    have h := horth i hi
    rw [hsymm P (c i), hP, map_add, map_smul, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [hsymm (c i) A] at h
    have hswap : (∑ j ∈ u, d j * I (c i) (c j)) =
        ∑ j ∈ u, d j * I (c j) (c i) :=
      Finset.sum_congr rfl fun j _ => by rw [hsymm (c i) (c j)]
    rw [hswap] at h
    linarith [mul_pos hr (hA i)]
  let b : T → ℝ := fun i => min (d i) 0
  have hb (i : T) : b i ≤ 0 := min_le_right _ _
  have hb_out (i : T) (hi : i ∉ s) : b i = 0 := min_eq_right (hout i hi)
  have hterm (i : T) (_ : i ∈ s) :
      0 ≤ ∑ j ∈ s, b i * b j * I (c j) (c i) := by
    by_cases hbi : b i = 0
    · simp [hbi]
    have hdi : d i ≤ 0 := by
      by_contra! h
      exact hbi (min_eq_right h.le)
    have hle : (∑ j ∈ s, b j * I (c j) (c i)) ≤
        ∑ j ∈ u, d j * I (c j) (c i) := by
      rw [Finset.sum_subset (f := fun j => b j * I (c j) (c i))
        (show s ⊆ u from Finset.subset_union_left)
        (fun j _ hj => by rw [hb_out j hj, zero_mul])]
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = i
      · subst j
        simp [b, min_eq_left hdi]
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hoff j i hji)
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_nonneg_of_nonpos_of_nonpos (hb i) (hle.trans (hsum i ‹i ∈ s›).le)
  have hnonneg (i : T) : 0 ≤ d i := by
    by_cases hi : i ∈ s
    · by_contra! h
      have hbi : b i ≠ 0 := by simpa [b, min_eq_left h.le] using h.ne
      exact (not_lt_of_ge (Finset.sum_nonneg hterm)) (hneg b ⟨i, hi, hbi⟩)
    · exact hout i hi
  exact ⟨r, u, d, hr, fun i _ => hnonneg i, hP⟩
