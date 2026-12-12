import OMAStatements.S_mo_306250
import Mathlib

open OMA.S_mo_306250

theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  have closed : ∀ f h : G → R, IsBiInvariant K f → IsBiInvariant K h →
      IsBiInvariant K (conv f h) := by
    intro f h hf hh a b x
    unfold conv
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft (a.val))
    intro y
    have ha : f (a.val * y) = f y := by simpa using hf a 1 y
    have hb : h (y⁻¹ * x * b.val) = h (y⁻¹ * x) := by
      simpa using hh 1 b (y⁻¹ * x)
    change f y * h (y⁻¹ * x) =
      f (a.val * y) * h ((a.val * y)⁻¹ * (a.val * x * b.val))
    rw [ha, ← hb, show (a.val * y)⁻¹ * (a.val * x * b.val) =
      y⁻¹ * x * b.val by group]
  constructor
  · intro f h hf hh
    refine ⟨?_, ?_, closed f h hf hh⟩
    · intro a b x
      exact congrArg₂ (· + ·) (hf a b x) (hh a b x)
    · intro r a b x
      exact congrArg (r * ·) (hf a b x)
  · intro hs f h hf hh
    have invEq (u : G → R) (hu : IsBiInvariant K u) (x : G) : u x⁻¹ = u x := by
      obtain ⟨a, b, e⟩ := hs x
      rw [e, hu a b x]
    funext x
    rw [← invEq _ (closed f h hf hh) x]
    unfold conv
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro y
    change f y * h (y⁻¹ * x⁻¹) = h (x * y) * f ((x * y)⁻¹ * x)
    rw [← mul_inv_rev, invEq h hh, show (x * y)⁻¹ * x = y⁻¹ by group,
      invEq f hf, mul_comm]
