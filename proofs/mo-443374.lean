import OMAStatements.S_mo_443374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_443374.main := by
  intro S M _ _ L R rev h0 hrev hc
  have uniq : ∀ a b c : M, a + b = 0 → a + c = 0 → b = c := fun a b c h1 h2 =>
    left_neg_eq_right_neg ((add_comm b a).trans h1) h2
  have inj : Function.Injective L := fun s t h =>
    hc s t h (uniq (L s) _ _ (h0 s) (by rw [h]; exact h0 t))
  refine ⟨inj, ?_, ?_⟩
  · intro s
    apply inj
    rw [hrev]
    refine uniq (R s) _ _ ?_ ?_
    · rw [← hrev s]; exact h0 (rev s)
    · rw [add_comm]; exact h0 s
  · intro s t
    constructor
    · intro h
      apply inj
      rw [hrev]
      refine uniq (L s) _ _ ?_ (h0 s)
      rw [← map_add, h, map_zero]
    · rintro rfl
      apply inj
      rw [map_add, hrev, h0, map_zero]
