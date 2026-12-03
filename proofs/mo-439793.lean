import OMAStatements.S_mo_439793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have h_inj : Function.Injective A.col := by
    intro i j hij
    by_contra hne
    have hli := hA i j hne
    have h01 : (0 : Fin 2) = 1 := hli.injective hij
    exact absurd h01 (by decide)
  have h_nz : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    let j : Fin 4 := if i = 0 then 1 else 0
    have hne : i ≠ j := by fin_cases i <;> decide
    have hli := hA i j hne
    exact hli.ne_zero 0
  let f : Fin 4 → {v : Fin 2 → ZMod 2 // v ≠ 0} := fun i => ⟨A.col i, h_nz i⟩
  have hf : Function.Injective f := fun i j hij => h_inj (congrArg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective f hf
  have h1 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have h2 : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by decide
  omega
