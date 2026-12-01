import OMAStatements.S_mo_173139

section

open OMA.S_mo_173139

private def unitCoord (a i : Fin 3) : ℂ :=
  if i = a then 1 else 0

private theorem unitCoord_ne_zero (a : Fin 3) : unitCoord a ≠ 0 := by
  intro h
  simpa [unitCoord] using congrFun h a

private def coordinateFlag (a b : Fin 3) (hab : a ≠ b) : Flag where
  p := unitCoord a
  l := unitCoord b
  p_ne := unitCoord_ne_zero a
  l_ne := unitCoord_ne_zero b
  incident := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = a
    · subst i
      simp [unitCoord, hab]
    · simp [unitCoord, hi]

private theorem unitCoord_bounds (a low high : Fin 3) :
    (∀ i, i < low ∨ high < i → unitCoord a i = 0) ↔ low ≤ a ∧ a ≤ high := by
  constructor
  · intro h
    refine ⟨le_of_not_gt ?_, le_of_not_gt ?_⟩
    · intro hlt
      simpa [unitCoord] using h a (Or.inl hlt)
    · intro hlt
      simpa [unitCoord] using h a (Or.inr hlt)
  · rintro ⟨hlo, hhi⟩ i hi
    have hne : i ≠ a := by
      rintro rfl
      exact hi.elim (not_lt_of_ge hlo) (not_lt_of_ge hhi)
    simp [unitCoord, hne]

private theorem coordinateFlag_mem {a b : Fin 3} {hab : a ≠ b}
    {s t : Equiv.Perm (Fin 3)} :
    coordinateFlag a b hab ∈ richardson s t ↔
      (s 0 ≤ a ∧ a ≤ t 0) ∧ (t 2 ≤ b ∧ b ≤ s 2) :=
  (unitCoord_bounds a (s 0) (t 0)).and (unitCoord_bounds b (t 2) (s 2))

private theorem translate_coordinateFlag (σ : Equiv.Perm (Fin 3)) (a b : Fin 3)
    (hab : a ≠ b) :
    translate σ (coordinateFlag a b hab) =
      coordinateFlag (σ a) (σ b) (σ.injective.ne hab) := by
  simp only [translate, coordinateFlag, Flag.mk.injEq]
  constructor <;> funext i <;> simp [unitCoord, Equiv.symm_apply_eq]

/-- Swapping coordinates 1 and 2 gives a point support with a gap at coordinate 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := by
  intro hmain
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let w : Equiv.Perm (Fin 3) := σ.trans (Equiv.swap 0 1)
  have hbruhat : bruhatLE (Equiv.refl _) w := by
    exact ⟨by decide, by decide⟩
  obtain ⟨s, t, _, heq⟩ := hmain σ (Equiv.refl _) w hbruhat
  have allowed (a b : Fin 3) (hab : a ≠ b) (ha : a ≤ 1) :
      (s 0 ≤ σ a ∧ σ a ≤ t 0) ∧ (t 2 ≤ σ b ∧ σ b ≤ s 2) := by
    have hin : coordinateFlag a b hab ∈ richardson (Equiv.refl _) w :=
      coordinateFlag_mem.mpr ⟨⟨Fin.zero_le a, ha⟩, Fin.zero_le b, Fin.le_last b⟩
    apply (coordinateFlag_mem (hab := σ.injective.ne hab)).mp
    rw [← heq, ← translate_coordinateFlag σ a b hab]
    exact ⟨coordinateFlag a b hab, hin, rfl⟩
  have h₀ := allowed 0 1 (by decide) (by decide)
  have h₂ := allowed 1 0 (by decide) (by decide)
  change (s 0 ≤ 0 ∧ 0 ≤ t 0) ∧ (t 2 ≤ 2 ∧ 2 ≤ s 2) at h₀
  change (s 0 ≤ 2 ∧ 2 ≤ t 0) ∧ (t 2 ≤ 0 ∧ 0 ≤ s 2) at h₂
  have hmiddle : coordinateFlag 1 0 (by decide) ∈ richardson s t :=
    coordinateFlag_mem.mpr
      ⟨⟨h₀.1.1.trans (by decide), (show (1 : Fin 3) ≤ 2 by decide).trans h₂.1.2⟩, h₂.2⟩
  rw [← heq] at hmiddle
  obtain ⟨x, hx, hx'⟩ := hmiddle
  have hxzero := hx.1 2 (Or.inr (show w 0 < 2 by decide))
  have hone := congrArg (fun y : Flag => y.p 1) hx'
  change x.p 2 = unitCoord 1 1 at hone
  rw [hxzero] at hone
  simp [unitCoord] at hone

end
