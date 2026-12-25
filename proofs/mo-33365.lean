import OMAStatements.S_mo_33365

/-!
Source: https://mathoverflow.net/questions/33365
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_33365.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      intro p tape _
      refine ⟨rfl, by simp [OMA.S_mo_33365.steps], ?_⟩
      intro i
      simp [OMA.S_mo_33365.steps]
    | succ k ih =>
      intro p tape hones
      have hp : tape p = .s1 := hones p (le_refl p) (by omega)
      have hstep : OMA.S_mo_33365.step ⟨.B, p, tape⟩ =
          ⟨.B, p + 1, Function.update tape p .s2⟩ := by
        simp [OMA.S_mo_33365.step, OMA.S_mo_33365.rule, hp]
      have hrest : ∀ i : ℤ, p + 1 ≤ i → i < (p + 1) + (k : ℕ) →
          Function.update tape p .s2 i = .s1 := by
        intro i hi1 hi2
        have hne : i ≠ p := by omega
        rw [Function.update_of_ne hne]
        exact hones i (by omega) (by omega)
      have hres := ih (p + 1) (Function.update tape p .s2) hrest
      dsimp only at hres ⊢
      rw [OMA.S_mo_33365.steps, hstep]
      refine ⟨hres.1, by rw [hres.2.1]; push_cast; ring, ?_⟩
      intro i
      rw [hres.2.2 i]
      by_cases hip : i = p
      · subst i
        have h1 : ¬ (p + 1 ≤ p ∧ p < p + 1 + (k : ℕ)) := by omega
        have h2 : p ≤ p ∧ p < p + ((k + 1 : ℕ) : ℤ) := by omega
        simp [h1, h2]
      · rw [Function.update_of_ne hip]
        by_cases hcond : p + 1 ≤ i ∧ i < p + 1 + (k : ℕ)
        · have hcond' : p ≤ i ∧ i < p + ((k + 1 : ℕ) : ℤ) := by omega
          rw [if_pos hcond, if_pos hcond']
        · have hcond' : ¬ (p ≤ i ∧ i < p + ((k + 1 : ℕ) : ℤ)) := by omega
          rw [if_neg hcond, if_neg hcond']
  · intro k
    induction k with
    | zero =>
      intro p tape _
      refine ⟨rfl, by simp [OMA.S_mo_33365.steps], ?_⟩
      intro i
      simp [OMA.S_mo_33365.steps]
    | succ k ih =>
      intro p tape hones
      have hp : tape p = .s1 := hones p (by omega) (le_refl p)
      have hstep : OMA.S_mo_33365.step ⟨.A, p, tape⟩ =
          ⟨.A, p - 1, Function.update tape p .s2⟩ := by
        simp [OMA.S_mo_33365.step, OMA.S_mo_33365.rule, hp, sub_eq_add_neg]
      have hrest : ∀ i : ℤ, (p - 1) - (k : ℕ) < i → i ≤ p - 1 →
          Function.update tape p .s2 i = .s1 := by
        intro i hi1 hi2
        have hne : i ≠ p := by omega
        rw [Function.update_of_ne hne]
        exact hones i (by omega) (by omega)
      have hres := ih (p - 1) (Function.update tape p .s2) hrest
      dsimp only at hres ⊢
      rw [OMA.S_mo_33365.steps, hstep]
      refine ⟨hres.1, by rw [hres.2.1]; push_cast; ring, ?_⟩
      intro i
      rw [hres.2.2 i]
      by_cases hip : i = p
      · subst i
        have h1 : ¬ (p - 1 - (k : ℕ) < p ∧ p ≤ p - 1) := by omega
        have h2 : p - ((k + 1 : ℕ) : ℤ) < p ∧ p ≤ p := by omega
        simp [h1, h2]
      · rw [Function.update_of_ne hip]
        by_cases hcond : p - 1 - (k : ℕ) < i ∧ i ≤ p - 1
        · have hcond' : p - ((k + 1 : ℕ) : ℤ) < i ∧ i ≤ p := by omega
          rw [if_pos hcond, if_pos hcond']
        · have hcond' : ¬ (p - ((k + 1 : ℕ) : ℤ) < i ∧ i ≤ p) := by omega
          rw [if_neg hcond, if_neg hcond']
  · intro q
    cases q <;> decide
  · simp [OMA.S_mo_33365.step, OMA.S_mo_33365.rule, OMA.S_mo_33365.blankCfg]
