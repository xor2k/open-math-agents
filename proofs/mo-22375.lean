import OMAStatements.S_mo_22375
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_22375

theorem cast_orbit {L x d y e y' e' : ℤ} (h : Orbit L x d y e) (hy : y = y') (he : e = e') :
    Orbit L x d y' e' := by
  subst hy; subst he; exact h

theorem mem (L x d n : ℤ) : Orbit L x d (x + 2*n*L) (d - n*x - n^2*L) := by
  induction n using Int.induction_on with
  | zero => exact cast_orbit Orbit.start (by ring) (by ring)
  | succ i ih => exact cast_orbit (Orbit.affine (Orbit.finite ih)) (by ring) (by ring)
  | pred i ih => exact cast_orbit (Orbit.finite (Orbit.affine ih)) (by ring) (by ring)

theorem form {L x d y e : ℤ} (h : Orbit L x d y e) : ∃ n : ℤ,
    (y = x + 2*n*L ∨ y = -(x + 2*n*L)) ∧ e = d - n*x - n^2*L := by
  induction h with
  | start => exact ⟨0, Or.inl (by ring), by ring⟩
  | finite _ ih =>
    obtain ⟨n, h | h, he⟩ := ih
    · exact ⟨n, Or.inr (by rw [h]), he⟩
    · exact ⟨n, Or.inl (by rw [h]; ring), he⟩
  | affine _ ih =>
    obtain ⟨n, h | h, he⟩ := ih
    · exact ⟨n - 1, Or.inr (by rw [h]; ring), by rw [h, he]; ring⟩
    · exact ⟨n + 1, Or.inl (by rw [h]; ring), by rw [h, he]; ring⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_22375.main := by
  intro L x d
  refine ⟨fun y e => ⟨form, ?_⟩, ?_⟩
  · rintro ⟨n, h | h, he⟩
    · rw [h, he]; exact mem L x d n
    · rw [h, he]; exact OMA.S_mo_22375.Orbit.finite (mem L x d n)
  · by_cases h0 : L = 0 ∧ x = 0
    · left
      obtain ⟨hL, hx⟩ := h0
      refine ⟨hL, hx, fun y e h => ?_⟩
      obtain ⟨n, h, he⟩ := form h
      subst hL; subst hx
      simpa using And.intro h he
    · right
      refine ⟨fun n => (x + 2*n*L, d - n*x - n^2*L), ?_, fun n => mem L x d n⟩
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      by_cases hL : L = 0
      · have hx : x ≠ 0 := fun hx => h0 ⟨hL, hx⟩
        subst hL
        exact mul_right_cancel₀ hx (by linarith)
      · exact mul_right_cancel₀ hL (by linarith)
