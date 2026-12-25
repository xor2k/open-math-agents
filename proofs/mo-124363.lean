import OMAStatements.S_mo_124363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124363.main := by
  intro m B C D E h
  have hi : Function.Injective (C.prod B) := by
    intro x y hxy
    have h1 : C x = C y := congrArg Prod.fst hxy
    have h2 : B x = B y := congrArg Prod.snd hxy
    apply h
    simp only [h1, h2]
  have h3 := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at h3
  omega
