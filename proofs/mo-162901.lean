import OMAStatements.S_mo_162901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β ⟨hd0, hds, hdt⟩ ⟨h0, h0s, h0t⟩ ⟨hα, hαβ, hr⟩
  have hdiag : ∀ x y, α * d₀ x y ≤ d x y ∧ d x y ≤ β * d₀ x y := by
    intro x y
    have := hr x y x
    simp only [OMA.S_mo_162901.defect] at this
    have a1 := (hd0 x x).2 rfl
    have a2 := (h0 x x).2 rfl
    rw [a1, a2] at this
    have s1 := hds x y
    have s2 := h0s x y
    constructor <;> nlinarith [this.1, this.2]
  refine ⟨hdiag, ?_⟩
  intro x y z
  have := hr x y z
  simp only [OMA.S_mo_162901.defect] at this ⊢
  have c1 : 0 ≤ d x y + d y z - d x z := by linarith [hdt x y z]
  have c2 : 0 ≤ d₀ x y + d₀ y z - d₀ x z := by linarith [h0t x y z]
  constructor <;> intro h <;> nlinarith [this.1, this.2]
