import OMAStatements.S_mo_294263
open OMA.S_mo_294263
open LieAlgebra Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_294263.main := by
  intro L _ _ _ _ H _ h
  classical
  let I := ↥(LieSubalgebra.root (H := H))
  let χ : Option I → H → ℂ
    | none => 0
    | some i => i.val
  have mem_root (w : LieModule.Weight ℂ H L) :
      w ∈ LieSubalgebra.root (H := H) ↔ (w : H → ℂ) ≠ 0 := by
    simp [LieSubalgebra.root, LieModule.Weight.IsNonZero]
  have χ_inj : Function.Injective χ := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim ((mem_root j.val).mp j.property hij.symm)
    | some i =>
      cases j with
      | none => exact False.elim ((mem_root i.val).mp i.property hij)
      | some j =>
        exact congrArg some (Subtype.ext (DFunLike.coe_injective hij))
  let W (i : Option I) : LieSubmodule ℂ H L := rootSpace H (χ i)
  let A (i : Option I) : Submodule ℂ L := (W i).toSubmodule
  have hind : iSupIndep A := by
    have hW : iSupIndep W := (LieModule.iSupIndep_genWeightSpace ℂ H L).comp χ_inj
    rw [iSupIndep_def] at hW ⊢
    intro i
    change Disjoint (W i).toSubmodule (⨆ j, ⨆ (_ : j ≠ i), (W j).toSubmodule)
    simp_rw [← LieSubmodule.iSup_toSubmodule]
    exact LieSubmodule.disjoint_toSubmodule.mpr (hW i)
  have htop : iSup A = ⊤ := by
    change (⨆ i, (W i).toSubmodule) = ⊤
    rw [← LieSubmodule.iSup_toSubmodule]
    suffices hW : iSup W = ⊤ by rw [hW]; rfl
    apply top_unique
    rw [← LieModule.iSup_genWeightSpace_eq_top' ℂ H L]
    apply iSup_le
    intro w
    by_cases hw : (w : H → ℂ) = 0
    · simpa only [hw] using (le_iSup W none)
    · exact le_iSup W (some ⟨w, (mem_root w).mpr hw⟩)
  have hA := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let d (i : Option I) := Module.finrank ℂ (A i)
  let b₀ (i : Option I) : Module.Basis (Fin (d i)) ℂ (A i) := Module.finBasis ℂ (A i)
  let b := hA.collectedBasis b₀
  let eigenvalue (i : (i : Option I) × Fin (d i)) := χ i.1 h
  have hb (i : (i : Option I) × Fin (d i)) :
      ad ℂ L (h : L) (b i) = eigenvalue i • b i := by
    have hi : b i ∈ W i.1 := by
      change b i ∈ A i.1
      change (hA.collectedBasis b₀) i ∈ A i.1
      rw [show (hA.collectedBasis b₀) i = (b₀ i.1 i.2 : L) from
        congrFun (DirectSum.IsInternal.collectedBasis_coe hA b₀) i]
      exact (b₀ i.1 i.2).property
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hi h
  have hmat : LinearMap.toMatrix b b (ad ℂ L (h : L)) = Matrix.diagonal eigenvalue := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [← LinearMap.charpoly_toMatrix (ad ℂ L (h : L)) b, hmat, Matrix.charpoly_diagonal,
    Fintype.prod_sigma]
  simp only [eigenvalue, Fin.prod_const]
  rw [Fintype.prod_option]
  have hzero : d none = Module.finrank ℂ H := by
    change Module.finrank ℂ (rootSpace H 0) = Module.finrank ℂ H
    rw [rootSpace_zero_eq ℂ L H]
    rfl
  have hone (i : I) : d (some i) = 1 :=
    IsKilling.finrank_rootSpace_eq_one i.val ((mem_root i.val).mp i.property)
  simp only [χ, hzero, hone, Pi.zero_apply, map_zero, sub_zero, pow_one]
  rfl
