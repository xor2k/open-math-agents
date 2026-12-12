import OMAStatements.S_mo_229423

open OMA.S_mo_229423

theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hc : Continuous (commutator G) :=
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x y
    simp [commutator, mul_inv_rev, mul_assoc]
  · intro x y
    change x * y * x⁻¹ * y⁻¹ = 1 ↔ x * y = y * x
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  · have hw (p : G × G) (h : p.1 = 1 ∨ p.2 = 1) : commutator G p = 1 := by
      rcases h with h | h <;> simp [commutator, h]
    have hr : ∀ p q, (wedgeSetoid G).r p q → commutator G p = commutator G q := by
      intro p q h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · exact (hw p hp).trans (hw q hq).symm
    refine ⟨Quotient.lift (commutator G) hr, ⟨hc.quotient_lift hr, fun _ => rfl⟩, ?_⟩
    intro f hf
    funext z
    exact Quotient.inductionOn z fun p => hf.2 p
