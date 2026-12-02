import OMAStatements.S_mo_374445
import Mathlib

namespace OMA.H374445
open CategoryTheory Limits

abbrev D := FGModuleCat.{0} (ZMod 2)

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

noncomputable def F : C ⥤ C where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

noncomputable def hE (X Y : C) : (X ⊞ X ⟶ Y) ≃ (X ⟶ Y ⊞ Y) where
  toFun g := biprod.lift (biprod.inl ≫ g) (biprod.inr ≫ g)
  invFun h := biprod.desc (h ≫ biprod.fst) (h ≫ biprod.snd)
  left_inv g := by apply biprod.hom_ext' <;> simp
  right_inv h := by apply biprod.hom_ext <;> simp

lemma natL {X' X Y : C} (f : X' ⟶ X) (g : X ⟶ Y ⊞ Y) :
    (hE X' Y).symm (f ≫ g) = biprod.map f f ≫ (hE X Y).symm g := by
  apply biprod.hom_ext' <;> simp [hE]

lemma natR {X Y Y' : C} (f : X ⊞ X ⟶ Y) (g : Y ⟶ Y') :
    hE X Y' (f ≫ g) = hE X Y f ≫ biprod.map g g := by
  apply biprod.hom_ext <;> simp [hE]

noncomputable def adj : (F : C ⥤ C) ⊣ F := Adjunction.mkOfHomEquiv
  { homEquiv := fun X Y => hE X Y
    homEquiv_naturality_left_symm := fun f g => natL f g
    homEquiv_naturality_right := fun f g => natR f g }

lemma faithful : (F : C ⥤ C).Faithful where
  map_injective {X Y} f g h := by
    have := congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) h
    simpa [F] using this

lemma not_full (X : C) (hX : 𝟙 X ≠ 0) : ¬ (F : C ⥤ C).Full := by
  intro hF
  obtain ⟨f, hf⟩ := hF.map_surjective (X := X) (Y := X) (biprod.fst ≫ biprod.inr)
  have := congrArg (fun k => biprod.inl ≫ k ≫ biprod.snd) hf
  simp [F] at this
  exact hX this.symm

lemma finiteHom (X Y : D) : Finite (X ⟶ Y) := by
  have : Finite X.obj := Module.finite_of_finite (ZMod 2)
  have : Finite Y.obj := Module.finite_of_finite (ZMod 2)
  refine Finite.of_injective (fun f : X ⟶ Y => (f.hom.hom : X.obj → Y.obj)) ?_
  intro f g h
  ext x
  exact congrFun h x

lemma idX : 𝟙 (FGModuleCat.of (ZMod 2) (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg (fun k : FGModuleCat.of (ZMod 2) (ZMod 2) ⟶ FGModuleCat.of (ZMod 2) (ZMod 2) =>
    k.hom.hom (1 : ZMod 2)) h
  simp at this

lemma notMod {R : Type _} [Ring R] (e : D ≌ ModuleCat R) : False := by
  let X : D := FGModuleCat.of (ZMod 2) (ZMod 2)
  have hX : 𝟙 X ≠ 0 := idX
  let M := e.functor.obj X
  have hM : Nontrivial M := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    apply hX
    apply e.functor.map_injective
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let N : ModuleCat R := ModuleCat.of R (ℕ →₀ M)
  have hinf : Infinite (M ⟶ N) := by
    refine Infinite.of_injective (fun i : ℕ => ModuleCat.ofHom (Finsupp.lsingle i)) ?_
    intro i j h
    have := congrArg (fun k : M ⟶ N => k.hom m) h
    change Finsupp.single i m = Finsupp.single j m at this
    exact Finsupp.single_left_injective hm this
  have hfin : Finite (M ⟶ N) := by
    have := finiteHom (e.inverse.obj M) (e.inverse.obj N)
    exact Finite.of_equiv _ (e.fullyFaithfulInverse.homEquiv.symm)
  exact not_finite (M ⟶ N)

end OMA.H374445

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := by
  exact ⟨OMA.H374445.D, OMA.H374445.D, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.H374445.F, OMA.H374445.faithful, OMA.H374445.not_full _ OMA.H374445.idX,
    ⟨_, ⟨OMA.H374445.adj⟩⟩, ⟨_, ⟨OMA.H374445.adj⟩⟩,
    fun ⟨⟨R, _, ⟨e⟩⟩, _⟩ => OMA.H374445.notMod e⟩
