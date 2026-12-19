import OMAStatements.S_mo_433666
import Mathlib

open OMA.S_mo_433666 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433666.main) := by
  intro h
  classical
  have hF : FiniteRepresentationType ℝᵐᵒᵖ := by
    refine ⟨1, fun _ => ModuleCat.of ℝᵐᵒᵖ ℝᵐᵒᵖ, fun _ => ?_, fun M => ?_⟩
    · refine ⟨inferInstanceAs (Nontrivial ℝᵐᵒᵖ), fun U V hUV => ?_⟩
      rcases Ideal.eq_bot_or_top (U : Ideal ℝᵐᵒᵖ) with hU | hU
      · exact Or.inl hU
      · right
        have := hUV.inf_eq_bot
        change (U : Ideal ℝᵐᵒᵖ) ⊓ V = ⊥ at this
        rw [hU, top_inf_eq] at this
        exact this
    · let b := Module.Basis.ofVectorSpace ℝᵐᵒᵖ M
      exact ⟨_, fun _ => 0, ⟨b.repr.trans (finsuppLequivDFinsupp ℝᵐᵒᵖ)⟩⟩
  obtain ⟨number, -, -, -⟩ := h ℝ hF
  have : Countable ℝ :=
    (number.injective.comp MulOpposite.op_injective).countable
  exact Cardinal.not_countable_real (Set.countable_univ)
