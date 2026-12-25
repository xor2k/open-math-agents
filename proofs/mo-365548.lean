import OMAStatements.S_mo_365548

/-!
Source: https://mathoverflow.net/questions/365548
Credit: @Kay0k1

Chain-level Gysin construction in a shifted differential-group model. Pushing a dual cycle forward then applying either chain homotopy inverse gives homologous cycles, even after changing the source representative by a boundary. Duality data and chain maps are assumed.
-/

open OMA.S_mo_365548

theorem OMA.solution : type_of% @OMA.S_mo_365548.main := by
  intro A B C _ _ _ dA dB dC p D u v H K hp hu hv hH hK x y hx hy rel
  have bx : dB (p x) = 0 := by rw [hp, hx, map_zero]
  have ux : dC (u (p x)) = 0 := by rw [hu, bx, map_zero]
  refine ⟨ux, by rw [hv, hp, hy, map_zero, map_zero], ?_⟩
  obtain ⟨z, hz⟩ := rel
  have a := congrArg v (hH (p x))
  rw [bx, map_zero, add_zero, map_sub, ← hv] at a
  have b := hK (u (p x))
  rw [ux, map_zero, add_zero] at b
  refine ⟨v (H (p x)) - K (u (p x)) + v (p z), ?_⟩
  rw [map_add, map_sub, ← a, ← b, hv, hp, ← hz, map_sub, map_sub]
  abel
