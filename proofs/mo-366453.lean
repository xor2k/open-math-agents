import OMAStatements.S_mo_366453

open OMA.S_mo_366453
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
universe u v

namespace Counterexample

noncomputable abbrev P : ModuleCat.{v} (ULift.{u} ℤ) := ModuleCat.of _ (ULift.{v} ℤ)

noncomputable abbrev twice : P.{u,v} ⟶ P.{u,v} := (2 : ℤ) • 𝟙 _

noncomputable abbrev T : ModuleCat.{v} (ULift.{u} ℤ) := cokernel twice

noncomputable abbrev D := CochainComplex (ModuleCat.{v} (ULift.{u} ℤ)) ℤ

noncomputable def differential (i : ℤ) : P.{u,v} ⟶ P.{u,v} :=
  if i % 2 = 0 then 0 else if i = -1 then twice else 𝟙 _

noncomputable abbrev resolution : D.{u,v} :=
  CochainComplex.of (fun _ => P) differential (by
    intro i
    by_cases hi : i % 2 = 0
    · simp [differential, hi]
    · have h : (i + 1) % 2 = 0 := by omega
      simp [differential, h])

noncomputable abbrev stalk : D.{u,v} :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj T

noncomputable def stalkIso : stalk.{u,v}.X 0 ≅ T.{u,v} :=
  eqToIso (HomologicalComplex.single_obj_X_self _ _ _)

noncomputable def projection : resolution.{u,v} ⟶ stalk.{u,v} where
  f i := if hi : i = 0 then cokernel.π (twice.{u,v}) ≫ stalkIso.{u,v}.inv ≫ eqToHom (congrArg stalk.{u,v}.X hi.symm) else 0
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [HomologicalComplex.single_obj_d, comp_zero]
    by_cases hi : i + 1 = 0
    · have h : i = -1 := by omega
      subst i
      change 0 = CochainComplex.of.d _ differential (-1) ((-1 : ℤ) + 1) ≫ _
      rw [CochainComplex.of_d]
      simp [differential]
    · simp [hi]

lemma prev_up (i : ℤ) : (ComplexShape.up ℤ).prev i = i - 1 :=
  (ComplexShape.up ℤ).prev_eq' (show i - 1 + 1 = i by omega)

lemma next_up (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 :=
  (ComplexShape.up ℤ).next_eq' (show i + 1 = i + 1 from rfl)

lemma mono_twice : Mono (twice.{u,v}) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  have hh := congrArg (fun z : ULift.{v} ℤ => z.down) h
  change (2 : ℤ) • (x : ULift.{v} ℤ).down = (2 : ℤ) • (y : ULift.{v} ℤ).down at hh
  apply ULift.ext
  have h' : (2 : ℤ) * (x : ULift.{v} ℤ).down = 2 * (y : ULift.{v} ℤ).down := by
    simpa [zsmul_eq_mul] using hh
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h'

lemma resolution_exact (i : ℤ) (hi : i ≠ 0) : resolution.{u,v}.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i-1) i (i+1) (prev_up i) (next_up i)]
  have hf : (resolution.{u,v}.sc' (i-1) i (i+1)).f = differential (i-1) := by
    change CochainComplex.of.d _ differential (i-1) i = _
    have h (a b : ℤ) (hab : a + 1 = b) :
        CochainComplex.of.d (fun _ : ℤ => P.{u,v}) differential a b = differential a := by
      subst b
      exact CochainComplex.of_d _ _ _
    exact h _ _ (by omega)
  have hg : (resolution.{u,v}.sc' (i-1) i (i+1)).g = differential i := by
    change CochainComplex.of.d _ differential i (i+1) = _
    exact CochainComplex.of_d _ _ _
  by_cases he : i % 2 = 0
  · have ho : (i - 1) % 2 ≠ 0 := by omega
    have hn : i - 1 ≠ -1 := by omega
    apply (ShortComplex.exact_iff_epi _ (by rw [hg]; simp [differential, he]; rfl)).2
    rw [hf]
    change Epi (differential.{u,v} (i-1))
    simpa only [differential, if_neg ho, if_neg hn] using (inferInstance : Epi (𝟙 P.{u,v}))
  · have hz : (i - 1) % 2 = 0 := by omega
    apply (ShortComplex.exact_iff_mono _ (by rw [hf]; simp [differential, hz]; rfl)).2
    change Mono (CochainComplex.of.d _ differential i (i+1))
    rw [CochainComplex.of_d]
    by_cases hn : i = -1
    · simpa [differential, he, hn] using mono_twice.{u,v}
    · simpa only [differential, if_neg he, if_neg hn] using (inferInstance : Mono (𝟙 P.{u,v}))

lemma projection_quasiIso : QuasiIso (projection.{u,v}) := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    rw [quasiIsoAt_iff]
    let φ := (HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) 0).map projection.{u,v}
    change ShortComplex.QuasiIso φ
    have hf : (stalk.{u,v}.sc 0).f = 0 := HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 T _ _
    have hg : (stalk.{u,v}.sc 0).g = 0 := HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 T _ _
    have hgr : (resolution.{u,v}.sc 0).g = 0 := by
      change CochainComplex.of.d _ differential 0 ((ComplexShape.up ℤ).next 0) = 0
      rw [next_up, CochainComplex.of_d]
      simp [differential]
    apply (ShortComplex.quasiIso_iff_of_zeros' φ hgr hf hg).2
    have hτ : φ.τ₂ = cokernel.π (twice.{u,v}) ≫ stalkIso.{u,v}.inv := by
      change projection.{u,v}.f 0 = _
      simp [projection]
    have hfr : (resolution.{u,v}.sc 0).f = twice.{u,v} := by
      change CochainComplex.of.d _ differential ((ComplexShape.up ℤ).prev 0) 0 = _
      rw [prev_up]
      change CochainComplex.of.d _ differential (-1) ((-1 : ℤ) + 1) = _
      rw [CochainComplex.of_d]
      simp [differential]
    constructor
    · let S := ShortComplex.mk (twice.{u,v}) (cokernel.π (twice.{u,v})) (cokernel.condition _)
      refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₂ := S)
        (Iso.refl P.{u,v}) (Iso.refl P.{u,v}) stalkIso.{u,v} ?_ ?_)).2 ?_
      · change 𝟙 P.{u,v} ≫ twice.{u,v} = _ ≫ 𝟙 P.{u,v}
        simp only [Category.id_comp]
        exact hfr.symm
      · change 𝟙 P.{u,v} ≫ cokernel.π (twice.{u,v}) = φ.τ₂ ≫ stalkIso.{u,v}.hom
        rw [Category.id_comp, hτ]
        change cokernel.π (twice.{u,v}) = (cokernel.π (twice.{u,v}) ≫ stalkIso.{u,v}.inv) ≫ stalkIso.{u,v}.hom
        simp
      · exact S.exact_of_g_is_cokernel (cokernelIsCokernel _)
    · change Epi φ.τ₂
      rw [hτ]
      change Epi (cokernel.π (twice.{u,v}) ≫ stalkIso.{u,v}.inv)
      infer_instance
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    apply IsZero.isIso
    · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (resolution_exact i hi)
    · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)

lemma torsion_hom_zero (f : T.{u,v} ⟶ P.{u,v}) : f = 0 := by
  apply (cancel_epi (cokernel.π (twice.{u,v}))).1
  rw [comp_zero]
  let g := cokernel.π (twice.{u,v}) ≫ f
  change g = 0
  have hg : (2 : ℤ) • g = 0 := by
    rw [← Category.id_comp g, ← Preadditive.zsmul_comp]
    exact (cokernel.condition_assoc (twice.{u,v}) f).trans zero_comp
  apply ModuleCat.hom_ext
  ext x
  have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) x
  rw [ModuleCat.hom_zsmul, ModuleCat.hom_zero] at hx
  have hh : (2 : ℤ) * (g.hom x).down = 0 := by
    change (2 : ℤ) • (g.hom x).down = 0
    exact congrArg ULift.down hx
  have hz : (g.hom x).down = 0 := by omega
  exact hz

lemma nonzero_T : ¬ IsZero (T.{u,v}) := by
  intro h
  have : Epi (twice.{u,v}) := Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt _ _)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (twice.{u,v})).1 inferInstance
    (ULift.up 1 : ULift.{v} ℤ)
  have he : (2 : ℤ) * (x : ULift.{v} ℤ).down = 1 := by
    change (2 : ℤ) • (x : ULift.{v} ℤ).down = 1
    exact congrArg (fun z : ULift.{v} ℤ => z.down) hx
  omega

lemma no_quasiIso (k : stalk.{u,v} ⟶ resolution.{u,v}) (hk : QuasiIso k) : False := by
  have h : k = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    change k.f i = 0
    by_cases hi : i = 0
    · subst i
      apply (cancel_epi (stalkIso.{u,v}.inv)).1
      rw [comp_zero]
      exact torsion_hom_zero (stalkIso.{u,v}.inv ≫ k.f 0)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
  subst k
  have hz : IsIso (0 : stalk.{u,v}.homology 0 ⟶ resolution.{u,v}.homology 0) := by
    have hh := (quasiIsoAt_iff_isIso_homologyMap (0 : stalk.{u,v} ⟶ resolution.{u,v}) 0).1
      ((quasiIso_iff _).1 hk 0)
    change IsIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).map
      (0 : stalk.{u,v} ⟶ resolution.{u,v})) at hh
    rw [Functor.map_zero] at hh
    exact hh
  have hzero : IsZero (stalk.{u,v}.homology 0) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (0 : stalk.{u,v}.homology 0 ⟶ resolution.{u,v}.homology 0)).1
    simp
  have he := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff] at he
  have hm := (ShortComplex.exact_iff_mono (stalk.{u,v}.sc 0)
    (HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 T _ _)).1 he
  have hg : (stalk.{u,v}.sc 0).g = 0 := HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 T _ _
  rw [hg] at hm
  have hzs : IsZero (stalk.{u,v}.X 0) := by
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (stalk.{u,v}.sc 0).X₂ = 0
    apply (cancel_mono (0 : (stalk.{u,v}.sc 0).X₂ ⟶ (stalk.{u,v}.sc 0).X₃)).1
    exact (Category.id_comp _).trans zero_comp.symm
  exact nonzero_T.{u,v} (hzs.of_iso stalkIso.{u,v}.symm)

open HomologicalComplex.homotopyCofiber in
noncomputable def zeroConeIso (X : D.{u,v}) :
    X ≅ CochainComplex.mappingCone (0 : (0 : D.{u,v}) ⟶ X) := by
  let f : (0 : D.{u,v}) ⟶ X := 0
  let ir := HomologicalComplex.homotopyCofiber.inr f
  have he (i : ℤ) : IsIso (inrX f i) := by
    refine ⟨sndX f i, inrX_sndX f i, ?_⟩
    have hij : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    apply ext_to_X f i (i+1) hij
    · have hzero := (HomologicalComplex.eval _ (ComplexShape.up ℤ) (i+1)).map_isZero
        (isZero_zero (D.{u,v}))
      exact hzero.eq_of_tgt _ _
    · simp [Category.assoc, inrX_sndX]
  refine HomologicalComplex.Hom.isoOfComponents (fun i => @asIso _ _ _ _ (inrX f i) (he i)) ?_
  intro i j hij
  exact ir.comm i j

lemma dist_of_iso {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {Z X Y : C} (hz : IsZero Z) (b : X ⟶ Y) [IsIso b] :
    Triangle.mk (0 : Z ⟶ X) b 0 ∈ distTriang C := by
  apply (rotate_distinguished_triangle _).2
  apply isomorphic_distinguished _ (contractible_distinguished X)
  let eZ : Z⟦(1 : ℤ)⟧ ≅ (0 : C) :=
    ((shiftFunctor C (1 : ℤ)).map_isZero hz).iso (isZero_zero C)
  refine Triangle.isoMk _ _ (Iso.refl X) (asIso b).symm eZ ?_ ?_ ?_
  · change b ≫ inv b = 𝟙 X ≫ 𝟙 X
    simp
  · change (0 : Y ⟶ Z⟦(1 : ℤ)⟧) ≫ eZ.hom = inv b ≫ (0 : X ⟶ (0 : C))
    exact zero_comp.trans comp_zero.symm
  · change (-(shiftFunctor C (1 : ℤ)).map (0 : Z ⟶ X)) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 X) =
      eZ.hom ≫ (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧)
    rw [Functor.map_zero, neg_zero]
    exact zero_comp.trans comp_zero.symm

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := by
  intro H
  let p := projection
  let X := stalk
  let Y := resolution
  let Z : _ := (0 : CochainComplex (ModuleCat (ULift ℤ)) ℤ)
  have HH := H (ULift ℤ) Z Z Z Z X Y
  let Q := localize (ULift ℤ)
  change ∀ (a : Q.obj Z ⟶ Q.obj Z), _ at HH
  have hp : QuasiIso p := projection_quasiIso
  have hpi : IsIso (Q.map p) := by infer_instance
  let b : Q.obj X ⟶ Q.obj Y := inv (Q.map p)
  have hz : IsZero (Q.obj Z) := Q.map_isZero (isZero_zero _)
  have ht := dist_of_iso hz (𝟙 (Q.obj Z))
  have hs := dist_of_iso hz b
  have hf : QuasiIso (𝟙 Z) := inferInstance
  obtain ⟨k, hk⟩ := HH 0 (𝟙 _) 0 0 b 0
    (𝟙 Z) 0 0 ht hs (by simp) (by simp) (by simp) hf
  let eX := zeroConeIso X
  let eY := zeroConeIso Y
  have : QuasiIso k := hk
  exact no_quasiIso (eX.hom ≫ k ≫ eY.inv) (by infer_instance)
