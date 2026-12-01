import OMAStatements.S_mo_436583

open CategoryTheory OMA.S_mo_436583

/-- The nontrivial automorphisms noted in the MathOverflow discussion already occur
for the direct sum of two trivial characters. -/
theorem OMA.solution : type_of% @OMA.S_mo_436583.main := by
  intro p hp G hG hfin
  rintro ⟨S, F, hF⟩
  let X : Rep p G := ⟨1⟩
  let u : SL₂ p := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let conjugation (a : SL₂ p) : X ⟶ X := ⟨a, fun g => by
    change a * (1 : G →* SL₂ p) g = (1 : G →* SL₂ p) g * a
    simp⟩
  have heq : conjugation u = conjugation 1 :=
    F.map_injective (Subsingleton.elim _ _)
  have hentry := congrArg (fun f : X ⟶ X => (f.val : SL₂ p) 0 1) heq
  change (1 : ℚ_[p]) = (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 at hentry
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hentry
  exact one_ne_zero hentry
