import OMAStatements.S_mo_118432

open OMA.S_mo_118432

theorem OMA.solution : type_of% @OMA.S_mo_118432.main := by
  intro V _ _ Dx Dy hxy M k q P A
  have hDx : Commute Dx P :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute M.property (by
      intro D hD
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
      rcases hD with hD | hD <;> subst D
      · exact Commute.refl Dx
      · exact hxy)
  have hPA : Commute P A :=
    hDx.symm.add_right ((Commute.one_right P).smul_right (Complex.I * k))
  have happly (v : V) : P (A v) = A (P v) :=
    LinearMap.congr_fun hPA.eq v
  have hcomm (v : V) (c : ℂ) :
      (liftL P * liftB A q - liftB A q * liftL P) (v, c) = (-(c • P q), 0) := by
    change (P (A v - c • q) - (A (P v) - (0 : ℂ) • q), (0 : ℂ) - 0) = _
    simp [map_sub, map_smul, happly]
  refine ⟨hPA, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hzero := congrArg (fun F : Module.End ℂ (V × ℂ) => (F (0, 1)).1) h
      simpa [hcomm] using hzero
    · intro h
      apply LinearMap.ext
      rintro ⟨v, c⟩
      simp [hcomm, h]
  · intro μ
    change ((P μ, (0 : ℂ)) = (0, 0) ∧ (A μ - (1 : ℂ) • q, (0 : ℂ)) = (0, 0)) ↔ _
    simp [sub_eq_zero]
  · intro μ hP hA
    rw [← hA, happly, hP, map_zero]
