import OMAStatements.S_mo_323820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323820.main := by
  intro A B _ _ u v m n mono f hf ht hm
  have key : ∀ a, f (OMA.S_mo_323820.ev id u m a) ≤ OMA.S_mo_323820.ev f v n a ∧
      OMA.S_mo_323820.ev f v n a ≤ f (OMA.S_mo_323820.ev id u m a) := by
    intro a
    induction a with
    | atom a => exact ⟨le_refl _, le_refl _⟩
    | unit => exact ht
    | pair a b iha ihb =>
      exact ⟨(hm _ _).1.trans (mono _ _ _ _ iha.1 ihb.1),
        (mono _ _ _ _ iha.2 ihb.2).trans (hm _ _).2⟩
  refine ⟨OMA.S_mo_323820.ev f v n, ⟨fun _ => rfl, rfl, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro a b h
    exact (key a).2.trans ((hf h).trans (key b).1)
  · rintro G ⟨h1, h2, h3, _⟩
    funext a
    induction a with
    | atom a => exact h1 a
    | unit => exact h2
    | pair a b iha ihb => rw [h3, iha, ihb]; rfl
