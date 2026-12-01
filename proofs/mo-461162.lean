import OMAStatements.S_mo_461162

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open OMA.S_mo_461162

universe u v

private theorem singletonCoverBijective (X : TopCat.{u}) [DiscreteTopology X]
    (F : X.Presheaf (Type v)) (hF : F.IsSheaf) (U : Opens X) :
    Function.Bijective (pointRestrictions F U) := by
  let V : U → Opens X := fun x => pointOpen (x : X)
  have hcover : iSup V = U := by
    refine le_antisymm (iSup_le ?_) ?_
    · intro x
      exact Set.singleton_subset_iff.mpr x.2
    · intro x hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, Set.mem_singleton x⟩
  let G : X.Sheaf (Type v) := ⟨F, hF⟩
  refine (Function.bijective_iff_existsUnique _).2 fun s => ?_
  have hcompat : TopCat.Presheaf.IsCompatible F V s := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rfl
    · have hempty : V x ⊓ V y = ⊥ := by
        apply le_antisymm _ bot_le
        intro z hz
        have hx : z = (x : X) := Set.mem_singleton_iff.mp hz.1
        have hy : z = (y : X) := Set.mem_singleton_iff.mp hz.2
        exact (hxy (Subtype.ext (hx.symm.trans hy))).elim
      let _ := Types.isTerminalEquivUnique _ (G.isTerminalOfEqEmpty hempty)
      exact Subsingleton.elim _ _
  have gluing (W : Opens X) (hW : iSup V = W) :
      ∃! t : F.obj (op W),
        ∀ x, F.map (homOfLE ((le_iSup V x).trans hW.le)).op t = s x := by
    subst W
    exact hF.isSheafUniqueGluing_types s hcompat
  obtain ⟨t, ht, huniq⟩ := gluing U hcover
  exact ⟨t, funext ht, fun t' ht' => huniq t' (congrFun ht')⟩

private theorem coproductFails :
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X))))) := by
  intro h
  let : TopologicalSpace (ULift.{u} Bool) := ⊥
  let X := TopCat.of (ULift.{u} Bool)
  let : DiscreteTopology X := ⟨rfl⟩
  let F : X.Presheaf (Type v) := (Functor.const _).obj PUnit
  have hF : F.IsSheaf :=
    CategoryTheory.Presheaf.isSheaf_of_isTerminal _ Types.isTerminalPUnit
  obtain ⟨e⟩ := h X F hF ⊤
  let a : Σ x : (⊤ : Opens X), F.obj (op (pointOpen (x : X))) :=
    ⟨⟨ULift.up false, trivial⟩, PUnit.unit⟩
  let b : Σ x : (⊤ : Opens X), F.obj (op (pointOpen (x : X))) :=
    ⟨⟨ULift.up true, trivial⟩, PUnit.unit⟩
  have hab : a = b := e.symm.injective (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
  exact Bool.false_ne_true (congrArg (fun p => p.1.1.down) hab)

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  exact ⟨singletonCoverBijective, coproductFails⟩
