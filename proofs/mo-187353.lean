import OMAStatements.S_mo_187353

open OMA.S_mo_187353

namespace OMA.P187353

open CategoryTheory Limits Pretriangulated ZeroObject

universe v u

section
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem assoc_aux {P Q R : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ P) (h : (a ≫ b) ≫ (c ≫ a) = a) :
    a ≫ (b ≫ c) ≫ a = a := by
  simpa only [Category.assoc] using h

theorem cone_zero (F : FunctorialCone C) {f g : Arrow C} (φ : f ⟶ g) (h1 : φ.left = 0) (h2 : φ.right = 0) :
    F.cone.map φ = 0 := by
  let z : Arrow C := Arrow.mk (0 : (0 : C) ⟶ (0 : C))
  have hz : IsZero (F.cone.obj z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (F.dist z)).2
      (by
        change IsIso (0 : (0 : C) ⟶ (0 : C))
        exact ⟨0, (isZero_zero C).eq_of_src _ _, (isZero_zero C).eq_of_src _ _⟩)
  let a : f ⟶ z := Arrow.homMk (0 : f.left ⟶ (0 : C)) (0 : f.right ⟶ (0 : C)) (by simp [z])
  let b : z ⟶ g := Arrow.homMk (0 : (0 : C) ⟶ g.left) (0 : (0 : C) ⟶ g.right) (by simp [z])
  have e : φ = a ≫ b := by
    ext
    · rw [h1]; simp [a, b]
    · rw [h2]; simp [a, b]
  rw [e, F.cone.map_comp, hz.eq_of_tgt (F.cone.map a) 0, zero_comp]

theorem regular (F : FunctorialCone C) {W X : C} (w : W ⟶ X) : ∃ r : X ⟶ W, w ≫ r ≫ w = w := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle w
  obtain ⟨K, u, ε, hK⟩ := distinguished_cocone_triangle₁ w
  have hwg : w ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have huw : u ≫ w = 0 := comp_distTriang_mor_zero₁₂ _ hK
  let zW : Arrow C := Arrow.mk (0 : W ⟶ (0 : C))
  let zK : Arrow C := Arrow.mk (0 : K ⟶ (0 : C))
  let G : Arrow C := Arrow.mk g
  let α : zW ⟶ G := Arrow.homMk w (0 : (0 : C) ⟶ Z) (by simp [zW, G, hwg])
  let β : zK ⟶ zW := Arrow.homMk u (0 : (0 : C) ⟶ (0 : C)) (by simp [zW, zK])
  have iso : ∀ A : C, IsIso (F.conn.app (Arrow.mk (0 : A ⟶ (0 : C)))) := fun A =>
    (Triangle.isZero₂_iff_isIso₃ _ (F.dist (Arrow.mk (0 : A ⟶ (0 : C))))).1 (isZero_zero C)
  let cW : F.cone.obj zW ⟶ W⟦(1 : ℤ)⟧ := F.conn.app zW
  let cK : F.cone.obj zK ⟶ K⟦(1 : ℤ)⟧ := F.conn.app zK
  let cG : F.cone.obj G ⟶ X⟦(1 : ℤ)⟧ := F.conn.app G
  obtain ⟨iW, hW1, hW2⟩ : ∃ i : W⟦(1 : ℤ)⟧ ⟶ F.cone.obj zW, cW ≫ i = 𝟙 _ ∧ i ≫ cW = 𝟙 _ := (iso W).out
  obtain ⟨iK, hK1, hK2⟩ : ∃ i : K⟦(1 : ℤ)⟧ ⟶ F.cone.obj zK, cK ≫ i = 𝟙 _ ∧ i ≫ cK = 𝟙 _ := (iso K).out
  have nα : F.cone.map α ≫ cG = cW ≫ w⟦(1 : ℤ)⟧' := F.conn.naturality α
  have nβ : F.cone.map β ≫ cW = cK ≫ u⟦(1 : ℤ)⟧' := F.conn.naturality β
  have hβα : F.cone.map β ≫ F.cone.map α = 0 := by
    rw [← F.cone.map_comp]
    exact cone_zero F _ (by simp [α, β, huw]) (by simp [α, β])
  let m : W⟦(1 : ℤ)⟧ ⟶ F.cone.obj G := iW ≫ F.cone.map α
  have hm : m ≫ cG = w⟦(1 : ℤ)⟧' := by
    simp only [m, Category.assoc, nα]
    rw [← Category.assoc, hW2, Category.id_comp]
  have hum : u⟦(1 : ℤ)⟧' ≫ m = 0 := by
    have e : u⟦(1 : ℤ)⟧' = iK ≫ F.cone.map β ≫ cW := by
      rw [nβ, ← Category.assoc, hK2, Category.id_comp]
    rw [e]
    simp only [m, Category.assoc]
    rw [← Category.assoc cW, hW1, Category.id_comp, hβα, comp_zero]
  obtain ⟨r1, hr1⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (rot_of_distTriang _ hK)) m
    (by
      change (-(u⟦(1 : ℤ)⟧')) ≫ m = 0
      rw [Preadditive.neg_comp, hum, neg_zero])
  have hr1' : m = w⟦(1 : ℤ)⟧' ≫ (-r1) :=
    hr1.trans ((Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm)
  have hd : cG ≫ g⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ (F.dist G)
  obtain ⟨n, hn⟩ := Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ hT) cG hd
  have hn' : cG = (-n) ≫ w⟦(1 : ℤ)⟧' :=
    hn.trans ((Preadditive.comp_neg _ _).trans (Preadditive.neg_comp _ _).symm)
  obtain ⟨r, hr⟩ := (shiftFunctor C (1 : ℤ)).map_surjective ((-r1) ≫ (-n))
  refine ⟨r, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
  refine ((shiftFunctor C (1 : ℤ)).map_comp w (r ≫ w)).trans ?_
  refine (congrArg (fun t => (shiftFunctor C (1 : ℤ)).map w ≫ t)
    ((shiftFunctor C (1 : ℤ)).map_comp r w)).trans ?_
  rw [hr]
  have := hm
  rw [hr1', hn'] at this
  exact assoc_aux _ _ _ this

theorem noInt (U : C) (e : End U ≃+* ℤ) : IsEmpty (FunctorialCone C) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨r, hr⟩ := regular F (e.symm 2 : End U)
  let r' : End U := r
  have h : (e.symm 2) * (r' * e.symm 2) = e.symm 2 := (Category.assoc _ _ _).trans hr
  have h2 := congrArg e h
  rw [map_mul, map_mul, RingEquiv.apply_symm_apply] at h2
  omega

theorem noExt {X Y : C} (f : X ⟶ Y) (hf : f ≠ 0) (h : ∀ g : Y ⟶ X, g = 0) : IsEmpty (FunctorialCone C) := by
  refine ⟨fun F => hf ?_⟩
  obtain ⟨r, hr⟩ := regular F f
  rw [← hr, h r, zero_comp, comp_zero]

end

theorem derivedInt [HasDerivedCategory.{1} (ModuleCat.{0} ℤ)] :
    IsEmpty (FunctorialCone (DerivedCategory (ModuleCat.{0} ℤ))) := by
  refine ⟨fun F => ?_⟩
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
  let t : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  obtain ⟨r, hr⟩ := regular F (S.map t)
  obtain ⟨r0, rfl⟩ := S.map_surjective r
  rw [← S.map_comp, ← S.map_comp] at hr
  have h := S.map_injective hr
  have h1 : (t ≫ r0 ≫ t).hom (1 : ℤ) = t.hom (1 : ℤ) := by rw [h]
  have h2 : (2 : ℤ) * r0.hom ((2 : ℤ) * 1) = (2 : ℤ) * 1 := h1
  have h3 : r0.hom ((2 : ℤ) * 1) = (2 : ℤ) * r0.hom (1 : ℤ) := r0.hom.map_smul (2 : ℤ) (1 : ℤ)
  rw [h3] at h2
  generalize (r0.hom (1 : ℤ) : ℤ) = k at h2
  have h4 : (2 : ℤ) * (2 * k) = 2 * 1 := h2
  omega

noncomputable def coneTriangle (A : Type 1) [Category.{0} A] [Abelian A] :
    Arrow (CochainComplex A ℤ) ⥤ Triangle (CochainComplex A ℤ) where
  obj φ := CochainComplex.mappingCone.triangle φ.hom
  map {φ ψ} a := CochainComplex.mappingCone.triangleMap φ.hom ψ.hom a.left a.right a.w.symm
  map_id φ := by
    ext1
    · rfl
    · rfl
    · exact CochainComplex.mappingCone.map_id φ.hom
  map_comp {φ ψ χ} a b := by
    ext1
    · rfl
    · rfl
    · exact CochainComplex.mappingCone.map_comp φ.hom ψ.hom χ.hom a.left a.right a.w.symm b.left b.right b.w.symm

theorem coherent (A : Type 1) [Category.{0} A] [Abelian A] [HasDerivedCategory.{1} A] :
      ∃ G : Arrow (CochainComplex A ℤ) ⥤ Triangle (DerivedCategory A),
        (∀ φ, G.obj φ ∈ distTriang (DerivedCategory A)) ∧
        Nonempty (G ⋙ firstArrow (DerivedCategory A) ≅ (DerivedCategory.Q (C := A)).mapArrow) := by
  refine ⟨coneTriangle A ⋙ DerivedCategory.Q.mapTriangle, fun φ => ?_, ⟨?_⟩⟩
  · exact DerivedCategory.mappingCone_triangle_distinguished φ.hom
  · refine NatIso.ofComponents (fun φ => Arrow.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · intro φ ψ a
      ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

end OMA.P187353

open OMA.P187353 in
theorem OMA.solution : type_of% @OMA.S_mo_187353.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ _ _ _
    exact ⟨fun ⟨F⟩ X Y f => regular F f, fun U ⟨e⟩ => noInt U e, fun X Y f hf h => noExt f hf h⟩
  · intro _
    exact derivedInt
  · intro A _ _ _
    exact coherent A
