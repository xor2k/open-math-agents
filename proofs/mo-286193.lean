import OMAStatements.S_mo_286193

/-!
Source: https://mathoverflow.net/questions/286193
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the group-algebra model case. For the Hopf algebra k[G] and a subgroup
K it is proved that the antipode is an involution and the counit is unital
(so (counit, 1) is a modular pair in involution), and that the antipode
restricts to the Hopf subalgebra k[K], the compatibility needed to pass to the
relative complex of the pair (k[G], k[K]). The relative Hopf cyclic complex for
the Connes-Moscovici algebra H_n and SO(n) is not constructed here.
-/

open OMA.S_mo_286193

theorem OMA.solution : type_of% @OMA.S_mo_286193.main := by
  intro k G _ _ K
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]
  · simp [MonoidAlgebra.one_def]
  · intro y
    induction y using MonoidAlgebra.induction_on with
    | of g => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, MonoidAlgebra.mapDomain_single]
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, MonoidAlgebra.mapDomain_add, hx, hy]
    | smul r x hx => rw [MonoidAlgebra.mapDomain_smul, map_smul, map_smul, MonoidAlgebra.mapDomain_smul, hx]
