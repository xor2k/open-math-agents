import OMAStatements.S_mo_427064

open OMA.S_mo_427064
open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  rintro ⟨hg, hu⟩
  let S : (n : ℕ) → Rule n := fun n => if n = 1 then @geodesic n else 0
  have hs : ∀ n, Admissible (S n) := by
    intro n
    unfold S
    split
    · exact hg n
    · refine ⟨contDiffOn_const, ?_, ?_⟩
      · intro J K A B _ _ _ _ _ v
        ext i <;> simp [push, OMA.S_mo_427064.eval]
      · intro J _ t _ v
        ext i <;> simp
  obtain ⟨c, hc⟩ := hu S hs
  have hv : ∀ n, Valid ((1, 0) : Jet n) := by
    intro n
    simp [Valid, OMA.S_mo_427064.Symmetric]
  have h₁ := congrArg (fun p : Vec 1 × Vec 1 => p.1 0) (hc 1 _ (hv 1) 1)
  have h₂ := congrArg (fun p : Vec 2 × Vec 2 => p.1 0) (hc 2 _ (hv 2) 1)
  simp [S, geodesic] at h₁ h₂
  exact one_ne_zero (h₁.trans h₂.symm)
