import OMAStatements.S_mo_239957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239957.main := by
  intro V W _ _ B q hq halt hker
  have hskew : ∀ x y, B x y = - B y x := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, AddMonoidHom.add_apply, halt] at h
    linarith
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  have hleft : ∀ x x' y, q x = q x' → B x y = B x' y := by
    intro x x' y h
    have h1 : q (x - x') = 0 := by rw [map_sub, h, sub_self]
    have h2 := (hker _).1 h1 y
    rw [map_sub, AddMonoidHom.sub_apply] at h2
    linarith
  have hF : ∀ x y, B (s (q x)) (s (q y)) = B x y := by
    intro x y
    rw [hleft _ x _ (hs (q x)), hskew, hleft _ y _ (hs (q y)), ← hskew]
  refine ⟨fun a b => B (s a) (s b), ⟨hF, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b c
    show B (s (a + b)) (s c) = B (s a) (s c) + B (s b) (s c)
    rw [← AddMonoidHom.add_apply, ← map_add]
    apply hleft
    rw [map_add, hs, hs, hs]
  · intro a b
    exact hskew _ _
  · intro a
    exact halt _
  · intro a h
    rw [← hs a]
    refine (hker _).2 fun y => ?_
    have h1 := h (q y)
    have h2 := hF (s a) y
    rw [hs a] at h2
    exact h2.symm.trans h1
  · intro G hG
    funext a b
    have h := hG.1 (s a) (s b)
    rw [hs, hs] at h
    exact h
