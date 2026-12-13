import OMAStatements.S_mo_265092
open CategoryTheory Limits OMA.S_mo_265092 HomologicalComplex
open CategoryTheory.Category

namespace MO265092
universe v u

lemma localized {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {X : C} (h : IsZero X) : IsZero (W.Q.obj X) := by
  constructor
  · intro Y
    obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
    refine ⟨⟨⟨W.Q.map (h.to_ Y)⟩, fun f => ?_⟩⟩
    refine Localization.induction_structuredArrow W.Q W (X := X)
      (fun a => a.hom = W.Q.map (h.to_ a.right)) ?_ ?_ ?_ (StructuredArrow.mk f)
    · change 𝟙 _ = W.Q.map (h.to_ X)
      rw [h.eq_of_src (h.to_ X) (𝟙 X), W.Q.map_id]
    · intro A B g φ ih
      change φ = W.Q.map (h.to_ A) at ih
      change φ ≫ W.Q.map g = W.Q.map (h.to_ B)
      rw [ih, ← Functor.map_comp, h.eq_of_src (h.to_ A ≫ g) (h.to_ B)]
    · intro A B g hg φ ih
      change φ = W.Q.map (h.to_ B) at ih
      change φ ≫ _ = W.Q.map (h.to_ A)
      rw [ih, h.eq_of_src (h.to_ B) (h.to_ A ≫ g), Functor.map_comp, assoc]
      exact (congrArg (W.Q.map (h.to_ A) ≫ ·)
        (Localization.isoOfHom W.Q W g hg).hom_inv_id).trans (comp_id _)
  · intro Y
    obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
    refine ⟨⟨⟨W.Q.map (h.from_ Y)⟩, fun f => ?_⟩⟩
    refine Localization.induction_costructuredArrow W.Q W (Y := X)
      (fun a => a.hom = W.Q.map (h.from_ a.left)) ?_ ?_ ?_ (CostructuredArrow.mk f)
    · change 𝟙 _ = W.Q.map (h.from_ X)
      rw [h.eq_of_tgt (h.from_ X) (𝟙 X), W.Q.map_id]
    · intro A B g φ ih
      change φ = W.Q.map (h.from_ B) at ih
      change W.Q.map g ≫ φ = W.Q.map (h.from_ A)
      rw [ih, ← Functor.map_comp, h.eq_of_tgt (g ≫ h.from_ B) (h.from_ A)]
    · intro A B g hg φ ih
      change φ = W.Q.map (h.from_ A) at ih
      change _ ≫ φ = W.Q.map (h.from_ B)
      rw [ih, h.eq_of_tgt (h.from_ A) (g ≫ h.from_ B), Functor.map_comp]
      exact (Localization.isoOfHom W.Q W g hg).inv_hom_id_assoc _

lemma sphere (C : Type u) [Category.{v} C] [HasZeroObject C] [HasBinaryCoproducts C] :
    IsZero (terminalSphere C) := by
  letI : HasZeroMorphisms C := HasZeroObject.zeroMorphismsOfZeroObject
  have h := (terminalIsTerminal (C := C)).isZero
  apply (IsZero.iff_id_eq_zero _).2
  unfold terminalSphere
  apply coprod.hom_ext <;> apply h.eq_of_src

open DerivedCategory
noncomputable section
local instance : HasDerivedCategory.{1} IntegerModules := integerDerived
abbrev P := ModuleCat.of ℤ ℤ
abbrev S (j : ℤ) := (single IntegerModules (ComplexShape.up ℤ) j).obj P
abbrev e (j : ℤ) := singleObjXSelf (ComplexShape.up ℤ) j P

def z (j : ℤ) : P ⟶ (S j).cycles j :=
  (S j).liftCycles (e j).inv _ rfl (by simp [S])

variable {j : ℤ} {K : IntegerComplex}

def ev (K : IntegerComplex) (j : ℤ) :
    (Q.obj (S j) ⟶ Q.obj K) → (P ⟶ K.homology j) := fun f =>
  z j ≫ (S j).homologyπ j ≫ (DerivedCategory.homologyFunctorFactors IntegerModules j).inv.app (S j) ≫
    (DerivedCategory.homologyFunctor IntegerModules j).map f ≫
    (DerivedCategory.homologyFunctorFactors IntegerModules j).hom.app K

lemma ev_map (f : S j ⟶ K) :
    ev K j (Q.map f) = (z j ≫ cyclesMap f j) ≫ K.homologyπ j := by
  unfold ev
  erw [homologyFunctorFactors_hom_naturality, Iso.inv_hom_id_app_assoc,
    homologyπ_naturality, assoc]

lemma onto (x : P ⟶ K.homology j) : ∃ f : S j ⟶ K, ev K j (Q.map f) = x := by
  let a := Projective.factorThru x (K.homologyπ j)
  let f : S j ⟶ K := mkHomFromSingle (a ≫ K.iCycles j) (by intros; simp)
  refine ⟨f, ?_⟩
  have ha : z j ≫ cyclesMap f j = a := by
    rw [← cancel_mono (K.iCycles j), assoc, cyclesMap_i, ← assoc]
    simp [z, f, mkHomFromSingle_f, e]
  rw [ev_map, ha, Projective.factorThru_comp]

lemma vanish (f : S j ⟶ K) (hf : ev K j (Q.map f) = 0) : Q.map f = 0 := by
  rw [ev_map] at hf
  obtain ⟨A, π, hp, x, hx⟩ :=
    (K.comp_homologyπ_eq_zero_iff_up_to_refinements (j-1) j (by simp) _).mp hf
  let a := Projective.factorThru (𝟙 P) π
  have he : f.f j = (e j).hom ≫ a ≫ x ≫ K.d (j-1) j := by
    rw [← toCycles_i, ← assoc x, ← hx, assoc π, Projective.factorThru_comp_assoc,
      id_comp, assoc (z j), cyclesMap_i, ← assoc (z j)]
    simp [z, e]
  let b := (e j).hom ≫ a ≫ x
  let t : ∀ i k, (ComplexShape.up ℤ).Rel k i → ((S j).X i ⟶ K.X k) :=
    fun i k _ => if hi : i = j then
      if hk : k = j-1 then hi.symm ▸ (hk.symm ▸ b) else 0 else 0
  have hh : f = Homotopy.nullHomotopicMap' t := by
    apply from_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (k₂ := j-1) (k₀ := j+1) (by simp) (by simp)]
    simp [S, t, b, he]
  rw [hh, Q_map_eq_of_homotopy _ (Homotopy.nullHomotopy' t), Functor.map_zero]

lemma value (f : S j ⟶ K) :
    ev K j (Q.map f) = z j ≫ (S j).homologyπ j ≫ homologyMap f j := by
  rw [ev_map, homologyπ_naturality, assoc]

lemma detect (f g : S j ⟶ K) (h : ev K j (Q.map f) = ev K j (Q.map g)) :
    Q.map f = Q.map g := by
  rw [value, value] at h
  rw [← sub_eq_zero, ← Q.map_sub]
  apply vanish
  rw [value, homologyMap_sub, Preadditive.comp_sub, Preadditive.comp_sub, h, sub_self]

lemma represent (f : Q.obj (S j) ⟶ Q.obj K) : ∃ g : S j ⟶ K, Q.map g = f := by
  obtain ⟨L, s, hs, g, rfl⟩ := right_fac f
  haveI : QuasiIso s := (isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨t, ht⟩ := onto (K := L) (j := j)
    (ev (S j) j (Q.map (𝟙 (S j))) ≫ inv (homologyMap s j))
  have h : Q.map (t ≫ s) = Q.map (𝟙 (S j)) := by
    apply detect
    rw [value] at ht
    rw [value, homologyMap_comp, ← assoc ((S j).homologyπ j), ← assoc, ht,
      assoc, IsIso.inv_hom_id, comp_id]
  rw [Q.map_comp, Q.map_id] at h
  refine ⟨t ≫ g, ?_⟩
  rw [Q.map_comp, show Q.map t = inv (Q.map s) by rw [← cancel_mono (Q.map s), h, IsIso.inv_hom_id]]

def evalOne (M : Type) [AddCommGroup M] [m : Module ℤ M] : (ℤ →ₗ[ℤ] M) ≃+ M where
  toFun f := f 1
  invFun x := LinearMap.toSpanSingleton ℤ M x
  left_inv f := by
    apply LinearMap.ext_ring
    simp only [LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ M _ m.toDistribMulAction.toMulAction _
  right_inv x := by
    simp only [LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ M _ m.toDistribMulAction.toMulAction _
  map_add' _ _ := rfl

def equiv (K : IntegerComplex) (j : ℤ) :
    (Q.obj (S j) ⟶ Q.obj K) ≃+ K.homology j := by
  let E : (Q.obj (S j) ⟶ Q.obj K) ≃+ (P ⟶ K.homology j) :=
    { toEquiv := Equiv.ofBijective (ev K j) (by
        constructor
        · intro f g h
          obtain ⟨f, rfl⟩ := represent f
          obtain ⟨g, rfl⟩ := represent g
          exact detect f g h
        · intro x
          obtain ⟨f, h⟩ := onto (K := K) (j := j) x
          exact ⟨Q.map f, h⟩)
      map_add' := by
        intro f g
        obtain ⟨f, rfl⟩ := represent f
        obtain ⟨g, rfl⟩ := represent g
        change ev K j (Q.map f + Q.map g) = ev K j (Q.map f) + ev K j (Q.map g)
        rw [← Q.map_add, value, value, value, homologyMap_add,
          Preadditive.comp_add, Preadditive.comp_add] }
  exact E.trans (ModuleCat.homAddEquiv.trans (evalOne (K.homology j)))

end
end MO265092

theorem OMA.solution : type_of% @OMA.S_mo_265092.main := by
  constructor
  · intro C _ _ _ W
    have h := MO265092.localized W (MO265092.sphere C)
    exact ⟨h, fun A q hq => h.of_iso (Localization.isoOfHom W.Q W q hq)⟩
  · exact fun K j => ⟨MO265092.equiv K j⟩
