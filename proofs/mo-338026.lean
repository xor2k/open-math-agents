import OMAStatements.S_mo_338026
open OMA.S_mo_338026
open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  classical
  intro h
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  have hU : IsLocallyClosed U := (isOpen_discrete U).isLocallyClosed
  have hV : IsLocallyClosed V := (isOpen_discrete V).isLocallyClosed
  have hcover : U ∪ V = Set.univ := by
    ext x
    cases x <;> simp [U, V]
  have hns : ¬ U ⊆ closure V := by
    rw [(isClosed_discrete V).closure_eq]
    intro hsub
    have hh := hsub (show false ∈ U by simp [U])
    simp [V] at hh
  let M : Vec := ModuleCat.of ℚ ℚ
  let K : Cpx := (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj M
  have hzero (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) := by
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
  have hfinite (_x : Bool) (i : ℤ) : FiniteDimensional ℚ (K.X i) := by
    by_cases hi : i = 0
    · subst i
      have e : K.X 0 ≅ M := by
        exact HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M 0 rfl
      exact FiniteDimensional.of_injective e.hom.hom (ModuleCat.mono_iff_injective e.hom |>.mp inferInstance)
    · haveI : Subsingleton (K.X i) := ModuleCat.isZero_iff_subsingleton.mp (hzero i hi)
      infer_instance
  have hb : ∃ a b : ℤ, ∀ (x : Bool) (i : ℤ), i < a ∨ b < i → IsZero (K.X i) := by
    refine ⟨0, 0, ?_⟩
    intro x i hi
    apply hzero
    rcases hi with hi | hi <;> omega
  obtain ⟨i, hin, hout⟩ :=
    h Bool U V hU hV hcover hns (fun _ => K) (fun _ => M) hfinite hb (fun _ => ⟨Iso.refl K⟩)
  obtain ⟨e⟩ := hin ⟨false, by simp [U]⟩
  have hz : IsZero (K.homology i) := hout true (by simp [U])
  have hm : IsZero M := hz.of_iso e.symm
  have heq : 𝟙 M = 0 := hm.eq_of_src _ _
  have : (1 : ℚ) = 0 := congrArg (fun f : M ⟶ M => f.hom (1 : ℚ)) heq
  exact one_ne_zero this
