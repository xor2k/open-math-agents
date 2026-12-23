import OMAStatements.S_mo_82224
import Mathlib

open OMA.S_mo_82224

namespace OMA_Helpers

theorem graph_card (K : Type) [Field K] (a : K) :
    Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = Nat.card K := by
  apply Nat.card_congr
  exact
    { toFun := fun q => q.val.2
      invFun := fun z => ⟨(a * z ^ 2, z), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.property.symm rfl)
      right_inv := fun _ => rfl }

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨hn, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z
    rw [mul_left_comm x (p : ℂ) y, mul_right_inj' hn]
  · rintro ⟨x, y, z, h, _, rfl, rfl, hz⟩
    simp [hn] at hz
    simp [hz] at h
  · exact ⟨0, 0, 1, by simp⟩
  · intro r _ K _ _ _ hK
    rw [CharP.cast_eq_zero K p]
    have hpos := pow_pos hp.pos r
    simp only [points, Nat.card_sum, graph_card, hK, poleSum]
    simp
    omega
