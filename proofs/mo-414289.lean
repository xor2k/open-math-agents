import OMAStatements.S_mo_414289

open OMA.S_mo_414289

-- This group algebra is the coordinate ring of the group scheme of cube roots of unity.
private abbrev CubeRootAlg := AddMonoidAlgebra ℚ (ZMod 3)

private theorem cubeRootPoint_apply (f : CubeRootAlg →ₐ[ℚ] ℚ)
    (a : Multiplicative (ZMod 3)) : f (AddMonoidAlgebra.of ℚ (ZMod 3) a) = 1 := by
  let χ := (AddMonoidAlgebra.lift ℚ ℚ (ZMod 3)).symm f
  change χ a = 1
  have ha : a ^ 3 = 1 := by
    apply Multiplicative.ext
    change (3 : ℕ) • a.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero 3 a.toAdd
  have hc : χ a ^ 3 = 1 := by rw [← map_pow, ha, map_one]
  exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_inj.mp (by simpa using hc)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  have : Module.Finite ℚ CubeRootAlg := Module.Finite.of_basis (AddMonoidAlgebra.basis (ZMod 3) ℚ)
  have : Subsingleton (Pts CubeRootAlg) := ⟨fun f g => by
    change (show CubeRootAlg →ₐ[ℚ] ℚ from f) = g
    apply (AddMonoidAlgebra.lift ℚ ℚ (ZMod 3)).symm.injective
    apply MonoidHom.ext
    intro a
    exact (cubeRootPoint_apply f a).trans (cubeRootPoint_apply g a).symm⟩
  have : Subsingleton (Pts ℚ) := inferInstanceAs (Subsingleton (ℚ →ₐ[ℚ] ℚ))
  have pointsEquiv : Pts CubeRootAlg ≃* Pts ℚ :=
    { toFun := fun _ => AlgHom.id ℚ ℚ
      invFun := fun _ => Bialgebra.counitAlgHom ℚ CubeRootAlg
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  obtain ⟨e⟩ := h CubeRootAlg ℚ ⟨pointsEquiv⟩
  let a := Multiplicative.ofAdd (1 : ZMod 3)
  let b := Multiplicative.ofAdd (0 : ZMod 3)
  have he : e (AddMonoidAlgebra.of ℚ (ZMod 3) a) = e (AddMonoidAlgebra.of ℚ (ZMod 3) b) :=
    (cubeRootPoint_apply e.toAlgEquiv.toAlgHom a).trans
      (cubeRootPoint_apply e.toAlgEquiv.toAlgHom b).symm
  have hab : a = b := AddMonoidAlgebra.of_injective (e.injective he)
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (congrArg Multiplicative.toAdd hab)
