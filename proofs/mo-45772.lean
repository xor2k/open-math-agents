import OMAStatements.S_mo_45772
import Mathlib

namespace Hlp
theorem one_hom {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (h : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) : Nat.card (G →* H) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => ?_⟩, ⟨1⟩⟩
  have key : ∀ f : G →* H, f = 1 := by
    intro f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker with hk | hk
    · exact absurd ⟨f.range, ⟨MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff f).mp hk)⟩⟩ h
    · ext x; simpa using (show x ∈ f.ker by rw [hk]; trivial)
  rw [key f, key g]
end Hlp
theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ h1 h2
  rw [Hlp.one_hom h1, Hlp.one_hom h2]
