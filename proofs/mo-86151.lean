import OMAStatements.S_mo_86151
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  constructor
  · intro B _ M mem
    apply le_antisymm _ bot_le
    apply iSup_le
    intro r
    have diagonal : ((mem r r ⇨ (mem r r)ᶜ) ⊓ ((mem r r)ᶜ ⇨ mem r r)) = ⊥ := by
      simp [himp_eq]
    exact (iInf_le _ r).trans_eq diagonal
  · refine ⟨Unit, fun _ _ => 1 / 2, ?_, ?_⟩
    · intro x y
      constructor <;> norm_num
    · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simp only [ciSup_unique, ciInf_unique, h, sub_self, abs_zero, sub_zero]
