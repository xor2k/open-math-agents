import OMAStatements.S_mo_139829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139829.main := by
  have h1 : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B),
      IsReduced B → IsReduced (A ⧸ RingHom.ker f) := by
    intro A B _ _ f hB
    exact isReduced_of_injective (RingHom.kerLift f) (RingHom.kerLift_injective f)
  refine ⟨h1, ?_, ?_⟩
  · intro h
    have : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
    have h2 := h.eq_zero _ this
    exact absurd h2 (by decide)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact h1 _ _ _ inferInstance
