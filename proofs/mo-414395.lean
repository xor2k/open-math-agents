import OMAStatements.S_mo_414395
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_414395

theorem srel_iff (a b : ℤ × ℤ) :
    SRel a b ↔ (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = -b.1 ∧ a.2 = -b.2) := by
  simp [SRel, Prod.ext_iff]

theorem step_inv (s t : T) (h : Step s t) : SRel (F s) (F t) := by
  induction h with
  | rotrot x => rw [srel_iff]; right; simp [F]
  | unitL x => rw [srel_iff]; left; simp [F]
  | unitR x => rw [srel_iff]; left; simp [F]
  | flype x => rw [srel_iff]; right; constructor <;> simp only [F] <;> ring
  | assoc x y z => rw [srel_iff]; left; constructor <;> simp only [F] <;> ring
  | congRot x y _ ih =>
    rw [srel_iff] at ih ⊢
    simp only [F]
    omega
  | congL x y z _ ih =>
    rw [srel_iff] at ih ⊢
    simp only [F]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2]; constructor <;> ring
  | congR x y z _ ih =>
    rw [srel_iff] at ih ⊢
    simp only [F]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2]; constructor <;> ring

theorem F_twist (n : ℕ) : F (twist n) = ((n : ℤ) + 1, 1) := by
  induction n with
  | zero => simp [twist, F]
  | succ n ih =>
    simp only [twist, F, ih]
    ext <;> push_cast <;> ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_414395.main := by
  refine ⟨OMA_Helpers.step_inv, ?_, ?_, ?_⟩
  · intro a b c h1 h2
    rw [OMA_Helpers.srel_iff] at *
    omega
  · intro a b h
    rw [OMA_Helpers.srel_iff] at *
    omega
  · intro m n h
    rw [OMA_Helpers.srel_iff, OMA_Helpers.F_twist, OMA_Helpers.F_twist] at h
    dsimp only at h
    omega
