import OMAStatements.S_mo_446314

/-! We use the ratio thinning suggested by mike on MathOverflow question 446314. -/

open OMA.S_mo_446314 Set MeasureTheory

private theorem push_sublist (lower upper : Rates) (state : Pair) (mark : Mark)
    (hstate : state.1.Sublist state.2) :
    (push lower upper state mark).1.Sublist (push lower upper state mark).2 := by
  classical
  by_cases h : retained lower upper state mark
  · simpa [push, h] using hstate.cons_cons mark.1
  · simpa [push, h] using hstate.cons mark.1

private theorem foldl_histories (lower upper : Rates) (marks : List Mark) (state : Pair)
    (hstate : state.1.Sublist state.2) :
    let result := marks.foldl (push lower upper) state
    result.1.Sublist result.2 ∧ result.2 = (marks.map Prod.fst).reverse ++ state.2 := by
  induction marks generalizing state with
  | nil => exact ⟨hstate, rfl⟩
  | cons mark marks ih =>
    obtain ⟨hsub, hupper⟩ :=
      ih (push lower upper state mark) (push_sublist lower upper state mark hstate)
    refine ⟨hsub, ?_⟩
    rw [List.foldl_cons, hupper]
    simp [push, List.reverse_cons, List.append_assoc]

private theorem precedes_foldl_take (lower upper : Rates) (marks : List Mark) (state : Pair)
    (hmarks : Consecutive state.2 marks) (j : ℕ) (m : Mark) (hm : marks[j]? = some m) :
    Precedes m.1 ((marks.take j).foldl (push lower upper) state).2 := by
  induction marks generalizing state j with
  | nil => simp at hm
  | cons mark marks ih =>
    change Precedes mark.1 state.2 ∧ Consecutive (mark.1 :: state.2) marks at hmarks
    cases j with
    | zero =>
      have heq : mark = m := by simpa using hm
      subst m
      exact hmarks.1
    | succ j =>
      rw [List.take_succ_cons, List.foldl_cons]
      exact ih (push lower upper state mark) hmarks.2 j (by simpa using hm)

private theorem ratio_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ a / b ∧ a / b ≤ 1 :=
  ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩

private theorem thinning_integrals {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ) :
    (∫ u in Ico (0 : ℝ) 1, (Ico 0 (a / b)).indicator (fun _ => b * c) u) = a * c ∧
    (∫ u in Ico (0 : ℝ) 1, ((Ico 0 (a / b))ᶜ).indicator (fun _ => b * c) u) =
      (b - a) * c := by
  obtain ⟨hr₀, hr₁⟩ := ratio_bounds ha hab
  have hmul : a / b * b = a :=
    div_mul_cancel_of_imp fun hb => le_antisymm (hb ▸ hab) ha
  have haccept : Ico (0 : ℝ) 1 ∩ Ico 0 (a / b) = Ico 0 (a / b) :=
    inter_eq_right.mpr (Ico_subset_Ico le_rfl hr₁)
  have hreject : Ico (0 : ℝ) 1 ∩ (Ico 0 (a / b))ᶜ = Ico (a / b) 1 := by
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_Ico, not_and, not_lt]
    exact ⟨fun ⟨⟨hu₀, hu₁⟩, h⟩ => ⟨h hu₀, hu₁⟩,
      fun ⟨hu, hu₁⟩ => ⟨⟨hr₀.trans hu, hu₁⟩, fun _ => hu⟩⟩
  constructor
  · rw [setIntegral_indicator measurableSet_Ico, haccept, setIntegral_const,
      Real.volume_real_Ico_of_le hr₀, sub_zero, smul_eq_mul, ← mul_assoc, hmul]
  · rw [setIntegral_indicator measurableSet_Ico.compl, hreject, setIntegral_const,
      Real.volume_real_Ico_of_le hr₁, smul_eq_mul, ← mul_assoc, sub_mul, one_mul, hmul]

theorem OMA.solution : type_of% @OMA.S_mo_446314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lower upper state marks hstate j
    obtain ⟨hsub, hupper⟩ := foldl_histories lower upper (marks.take j) state hstate
    refine ⟨hsub, hupper, ?_, fun _ => hsub.countP_le⟩
    intro t ht
    rw [← hupper]
    exact hsub.subset ht
  · intro lower upper horder state hstate marks hmarks j m hm
    have hsub := (foldl_histories lower upper (marks.take j) state hstate).1
    have hpast := precedes_foldl_take lower upper marks state hmarks j m hm
    have hrates := horder m.1 _ _ hsub hpast
    exact ⟨hsub, hpast, ratio_bounds hrates.1 hrates.2⟩
  · intro lower upper horder state hstate t c hpast
    have hrates := horder t _ _ hstate hpast
    exact thinning_integrals hrates.1 hrates.2 c
