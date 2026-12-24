import OMAStatements.S_mo_46344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46344.main := by
  intro A B C _ _ _ T
  have key : ∀ x : B, T.del6 (T.stack5 x) = x + T.stack4 (T.del5 x) := by
    apply T.generate
    · simp
    · exact T.deleteTop
    · intro x y hx hy
      simp only [map_add, hx, hy]
      abel
    · intro x hx
      simp only [map_neg, hx]
      abel
  have two_map : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (x : X),
      OMA.S_mo_46344.Two x → OMA.S_mo_46344.Two (f x) := by
    intro X Y _ _ f x hx
    unfold OMA.S_mo_46344.Two at *
    rw [← map_add, hx, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    have ret : ∀ x : B, OMA.S_mo_46344.Two x → T.del6 (T.stack5 x) = x := by
      intro x hx
      rw [key, hA _ (two_map T.del5 x hx), map_zero, add_zero]
    refine ⟨fun x hx => ⟨two_map T.stack5 x hx, ret x hx⟩, ?_⟩
    intro x y hx hy h
    rw [← ret x hx, ← ret y hy, h]
  · intro x hx hne h0
    have h := key x
    rw [h0, map_zero] at h
    have hs : T.stack4 (T.del5 x) = x := by
      have hx' : x + x = 0 := hx
      exact add_left_cancel (h.symm.trans hx'.symm)
    refine ⟨T.del5 x, two_map T.del5 x hx, ?_, hs⟩
    intro hz
    apply hne
    rw [← hs, hz, map_zero]
  · intro U V F _ _ _ r s l hd x hx f
    have hk : ∀ x : B, s (T.stack5 x) = l (r x) := by
      apply T.generate
      · simp
      · exact hd
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro x hx
        simp only [map_neg, hx]
    rw [hk, hx, map_zero, map_zero]
