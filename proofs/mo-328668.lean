import OMAStatements.S_mo_328668
open OMA.S_mo_328668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328668.main) := by
  intro h
  obtain ⟨D, hD⟩ := h (ZMod 2 × ZMod 2)
  let a : Module.Dual (ZMod 2) (ZMod 2 × ZMod 2) :=
    LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)
  let b : Module.Dual (ZMod 2) (ZMod 2 × ZMod 2) :=
    LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
  have hadd := map_add (D a b) (1, 0) (0, 1)
  have hsum : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by
    decide
  rw [hsum] at hadd
  simpa [hD, a, b] using hadd
