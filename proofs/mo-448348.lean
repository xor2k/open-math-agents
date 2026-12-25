import OMAStatements.S_mo_448348
import Mathlib

namespace OMA_Helpers

def e (K : Type) [Field K] (d c : ℕ) :
    OMA.S_mo_448348.points K d c ≃ Kˣ × (Fin d → K) where
  toFun p := (⟨p.1.1, p.1.2.1, p.2.1, by rw [mul_comm]; exact p.2.1⟩, p.1.2.2.1)
  invFun u := ⟨((u.1 : K), ((u.1⁻¹ : Kˣ) : K), u.2, 0), by simp, rfl⟩
  left_inv := by
    rintro ⟨⟨x, y, v, w⟩, h, hw⟩
    apply Subtype.ext
    have hw' : w = 0 := hw
    subst hw'
    rfl
  right_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext (Units.ext rfl) rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_448348.main := by
  intro K _ _ d c
  classical
  have h : Fintype.card K = Fintype.card Kˣ + 1 := by
    have h1 := Fintype.card_units (α := K)
    have h2 : 0 < Fintype.card K := Fintype.card_pos
    omega
  rw [Nat.card_congr (OMA_Helpers.e K d c), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, pow_succ]
  generalize Fintype.card K ^ d = a
  rw [h]
  ring
