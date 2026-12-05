import OMAStatements.S_mo_141090

open OMA.S_mo_141090 (branches)

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  constructor
  · intro n m hn hnonneg hmono
    have hinterval (s : ℤ) :
        branches n m s ↔ m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      unfold branches
      constructor
      · rintro ⟨hinterlace, _⟩
        have hfirst : s ≤ m 0 ∧ m 1 ≤ s := by
          simpa using hinterlace 0 (by omega)
        refine ⟨hfirst.2, hfirst.1, ?_⟩
        intro i hi hin
        have hpred : i - 1 + 1 = i := by omega
        have hpred_ne : i - 1 ≠ 0 := by omega
        have hupper : m i ≤ 0 := by
          simpa only [if_neg hpred_ne, hpred] using (hinterlace (i - 1) (by omega)).2
        exact le_antisymm hupper (hnonneg i hin)
      · rintro ⟨hlower, hupper, htail⟩
        constructor
        · intro i hi
          by_cases hzero : i = 0
          · subst i
            simpa using And.intro hupper hlower
          · simpa only [if_neg hzero, htail (i + 1) (by omega) hi] using
              And.intro (hnonneg i (by omega)) (le_refl (0 : ℤ))
        · have hlast : n - 1 ≠ 0 := by omega
          simpa only [if_neg hlast, abs_zero] using hnonneg (n - 1) (by omega)
    refine ⟨hinterval, ?_⟩
    intro s hs
    obtain ⟨hlower, hupper, htail⟩ := (hinterval s).mp hs
    have hordered : m 1 ≤ m 0 := hmono 0 (by omega)
    have hmin : branches n m (m 1) := (hinterval _).mpr ⟨le_rfl, hordered, htail⟩
    have hmax : branches n m (m 0) := (hinterval _).mpr ⟨hordered, le_rfl, htail⟩
    constructor
    · constructor
      · intro hleast
        exact le_antisymm hlower (hleast _ hmin)
      · intro heq t ht
        rw [← heq]
        exact ((hinterval t).mp ht).1
    · constructor
      · intro hgreatest
        exact le_antisymm (hgreatest _ hmax) hupper
      · intro heq t ht
        rw [← heq]
        exact ((hinterval t).mp ht).2.1
  · intro m s
    have hnoInterlace (i : ℕ) : ¬ i + 1 < 1 := by omega
    simp [branches, hnoInterlace, abs_le]
