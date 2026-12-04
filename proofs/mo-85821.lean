import OMAStatements.S_mo_85821
open OMA.S_mo_85821
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_85821.main := by
  classical
  intro X S hS hgen htriv hlift
  obtain ⟨n, j, p, hjp⟩ := htriv
  choose l hl using fun i : Fin n => hlift (Sigma.ι (fun _ : Fin n => structureModule X) i ≫ p)
  let q : (∐ fun _ : Fin n => structureModule X) ⟶ S.X₂ := Sigma.desc l
  have hq : q ≫ S.g = p := by
    apply Sigma.hom_ext
    intro i
    simpa [q, Category.assoc] using hl i
  let s : S.X₃ ⟶ S.X₂ := j ≫ q
  have hs : s ≫ S.g = 𝟙 S.X₃ := by
    simpa [s, Category.assoc, hq] using hjp
  let a : S.X₂ ⟶ S.X₂ := 𝟙 S.X₂ - S.g ≫ s
  have ha : a ≫ S.g = 0 := by
    simp [a, Preadditive.sub_comp, Category.assoc, hs]
  let hK : IsLimit (KernelFork.ofι S.f S.zero) := hS.fIsKernel
  let r : S.X₂ ⟶ S.X₁ := hK.lift (KernelFork.ofι a ha)
  have hr : r ≫ S.f = a :=
    hK.fac (KernelFork.ofι a ha) WalkingParallelPair.zero
  haveI : Mono S.f := hS.mono_f
  have hfr : S.f ≫ r = 𝟙 S.X₁ := by
    apply (cancel_mono S.f).mp
    rw [Category.assoc, hr]
    simp [a, Preadditive.comp_sub, ← Category.assoc, S.zero]
  haveI : Epi r := ⟨by
    intro Z b c h
    simpa [← Category.assoc, hfr] using congrArg (fun k => S.f ≫ k) h⟩
  obtain ⟨I, e, he⟩ := hgen
  haveI : Epi e := he
  exact ⟨I, e ≫ r, inferInstance⟩
