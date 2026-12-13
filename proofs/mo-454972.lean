import OMAStatements.S_mo_454972

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_454972

namespace Mo454972Disproof

noncomputable section

universe u

private abbrev zeroRing : CommRingCat.{u} := CommRingCat.of PUnit.{u + 1}
private abbrev realRing : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℝ)

private theorem countableFp (A : FpRing.{u}) : Countable A.obj := by
  letI : Algebra.FinitePresentation ℤ A.obj := A.property
  obtain ⟨n, f, hf, _⟩ :=
    Algebra.FinitePresentation.out (R := ℤ) (A := A.obj)
  letI : Countable (MvPolynomial (Fin n) ℤ) :=
    Function.Injective.countable
      (show Function.Injective
          (AddMonoidAlgebra.coeff : MvPolynomial (Fin n) ℤ → (Fin n →₀ ℕ) →₀ ℤ)
        from AddMonoidAlgebra.coeff_injective)
  exact hf.countable

private theorem trivialOfRealHom (A : FpRing.{u}) (f : realRing.{u} ⟶ A.obj) :
    Subsingleton A.obj := by
  let g : ULift.{u} ℝ →+* A.obj := f.hom
  rcases IsSimpleRing.injective_ringHom_or_subsingleton_codomain g with hg | hA
  · letI : Countable A.obj := countableFp A
    exact (not_countable (α := ULift.{u} ℝ) hg.countable).elim
  · exact hA

private def homToTrivial (R A : CommRingCat.{u}) (h : Subsingleton A) : R ⟶ A :=
  CommRingCat.ofHom ({
    toFun := fun _ => 0
    map_one' := h.elim _ _
    map_mul' := fun _ _ => h.elim _ _
    map_zero' := rfl
    map_add' := fun _ _ => h.elim _ _
  } : R →+* A)

private theorem homEqOfTrivial {R A : CommRingCat.{u}} (h : Subsingleton A)
    (f g : R ⟶ A) : f = g := by
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => h.elim _ _

private def fpHomEquiv (A : FpRing.{u}) :
    (zeroRing.{u} ⟶ A.obj) ≃ (realRing.{u} ⟶ A.obj) := by
  letI : Subsingleton ↥zeroRing.{u} :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  exact {
    toFun := fun f => homToTrivial _ _ f.hom.codomain_trivial
    invFun := fun f => homToTrivial _ _ (trivialOfRealHom A f)
    left_inv := fun f => homEqOfTrivial f.hom.codomain_trivial _ _
    right_inv := fun f => homEqOfTrivial (trivialOfRealHom A f) _ _
  }

private def sameSpec : restrictedSpec zeroRing.{u} ≅ restrictedSpec realRing.{u} := by
  refine NatIso.ofComponents (fun A => ?_) ?_
  · change (zeroRing.{u} ⟶ A.obj) ≅ (realRing.{u} ⟶ A.obj)
    exact (fpHomEquiv A).toIso
  · intro A B f
    apply ConcreteCategory.hom_ext
    intro x
    letI : Subsingleton (realRing.{u} ⟶ B.obj) :=
      ⟨fun p q => homEqOfTrivial (trivialOfRealHom B p) p q⟩
    exact Subsingleton.elim (α := realRing.{u} ⟶ B.obj) _ _

private theorem emptySheafHom (X : TopCat.{u}) (hX : IsEmpty X)
    {F G : TopCat.Sheaf (Type u) X} (f g : F ⟶ G) : f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.IsSheaf.section_ext (F := G.obj) G.property (U := U)
  intro x hx
  exact (hX.false x).elim

private theorem noSheafEquiv
    (e : smallZariskiTopos realRing.{u} ≌ smallZariskiTopos zeroRing.{u}) :
    False := by
  let X : TopCat.{u} := TopCat.of (PrimeSpectrum realRing.{u})
  let Y : TopCat.{u} := TopCat.of (PrimeSpectrum zeroRing.{u})
  have hY : IsEmpty Y := by
    change IsEmpty (PrimeSpectrum PUnit.{u + 1})
    infer_instance
  have hX : Nonempty X := by
    change Nonempty (PrimeSpectrum (ULift.{u} ℝ))
    infer_instance
  let F : TopCat.Sheaf (Type u) X := X.sheafToType (ULift.{u} Bool)
  let collapse : F ⟶ F := by
    refine ⟨{
      app := fun U => TypeCat.ofHom
        (fun (_ : U.unop → ULift.{u} Bool) (_ : U.unop) => (ULift.up true : ULift.{u} Bool))
      naturality := ?_
    }⟩
    intro U V i
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  have heq : collapse = 𝟙 F :=
    e.functor.map_injective
      (emptySheafHom Y hY (e.functor.map collapse) (e.functor.map (𝟙 F)))
  let U : (Opens X)ᵒᵖ := op ⊤
  let p : U.unop := ⟨Classical.choice hX, by change Classical.choice hX ∈ (⊤ : Opens X); simp⟩
  let evaluate (t : F ⟶ F) : Bool :=
    let sectionValue : U.unop → ULift.{u} Bool :=
      t.hom.app U (fun _ : U.unop => (ULift.up false : ULift.{u} Bool))
    (sectionValue p).down
  have h : true = false := congrArg evaluate heq
  cases h

end

end Mo454972Disproof

open Mo454972Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454972.main) := by
  rintro ⟨recover, respectsIso, recovers⟩
  obtain ⟨ez⟩ := recovers zeroRing
  obtain ⟨er⟩ := recovers realRing
  obtain ⟨em⟩ := respectsIso (restrictedSpec zeroRing) (restrictedSpec realRing) ⟨sameSpec⟩
  exact noSheafEquiv (er.symm.trans (em.symm.trans ez))

-- Compiler verification was unavailable because the sandbox has no Lean executable.
