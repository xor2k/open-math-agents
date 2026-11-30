import OMAStatements.S_mo_208566

open OMA.S_mo_208566

/-- The given element is the image of the identity in the multiplicatively written integers. -/
private theorem frobeniusGenerator_eq_one : frobeniusGenerator = 1 := by
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208566.main) := by
  intro h
  let G : ProfiniteGrp := ProfiniteGrp.ofFiniteGrp
    (FiniteGrp.of (ULift (Multiplicative (ZMod 2))))
  let g : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  let π : G →ₜ* profiniteIntegers := 1
  have hg : π g = frobeniusGenerator := frobeniusGenerator_eq_one.symm
  have heq := h.1 G π g hg
  have hmem : g ∈ (Subgroup.zpowers g).topologicalClosure ⊓ π.toMonoidHom.ker :=
    ⟨Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g), rfl⟩
  rw [heq, Subgroup.mem_bot] at hmem
  have h10 : (1 : ZMod 2) = 0 := congrArg (fun x : G => x.down.toAdd) hmem
  exact one_ne_zero h10
