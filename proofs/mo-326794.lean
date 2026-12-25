import OMAStatements.S_mo_326794
import Mathlib

open OMA.S_mo_326794

theorem OMA.solution : type_of% @OMA.S_mo_326794.main := by
  intro p hp K _ _ h
  obtain ⟨f,hf⟩ := h
  have one (x : {x : K // x ^ p = 1}) : x.val = 1 := by
    apply (frobenius K p).injective
    rw [map_one]
    exact x.property
  have inj : Function.Injective (fun i => (f i).2) := by
    intro i j e
    apply hf
    exact Prod.ext (Subtype.ext ((one _).trans (one _).symm)) e
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_fin] at le
  exact (show p < p * p by simpa using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hp.out.pos).not_ge le
