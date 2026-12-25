import OMAStatements.S_mo_433846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433846.main := by
  intro G X H _ _ _ o r hr1 hr F hF hFr
  have h1 : ∀ x, F 1 x = 1 := by
    intro x
    have h := hF 1 1 x
    rw [one_smul, mul_one] at h
    exact (left_eq_mul.mp h)
  have hinv : ∀ y, F (r y)⁻¹ y = 1 := by
    intro y
    have h := hF (r y)⁻¹ (r y) o
    rw [inv_mul_cancel, h1, hr, hFr, mul_one] at h
    exact h.symm
  refine ⟨⟨⟨fun h => F h.val o, h1 o⟩, ?_⟩, ?_, ?_⟩
  · intro a b
    have hb : (b : G) • o = o := b.2
    change F ((a : G) * (b : G)) o = F a o * F b o
    rw [hF, hb]
  · intro g x h hh
    change F h.val o = F g x
    rw [hh, hF, hF, hr, hFr, hinv, one_mul, mul_one]
  · intro f hf
    ext h
    have hh : (h : G) • o = o := h.2
    change f h = F h.val o
    apply hf h.val o h
    rw [hh, hr1, inv_one, one_mul, mul_one]
