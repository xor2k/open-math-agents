import OMAStatements.S_mo_429191
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  refine small_of_injective (β := Set (Σ Y : C, (Y ⟶ X)))
    (f := fun S : Sieve X => {p : Σ Y : C, (Y ⟶ X) | S.arrows p.2}) ?_
  intro S T h
  ext Y f
  have := Set.ext_iff.1 h ⟨Y, f⟩
  exact this
