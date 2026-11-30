import OMAStatements.S_mo_408686
import Mathlib

namespace OMA.P_mo_408686

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex Pretriangulated

lemma cone_exact {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (n : ℤ) : (mappingCone φ).ExactAt n := by
  have h : HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ _).map φ) := by
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact (HomologicalComplex.mem_quasiIso_iff φ).2 inferInstance
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  have h2 := ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).1 h
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _).1 h2 n

lemma not_retract {J : ModuleCat.{0} ℤ} [Injective J] (i : ModuleCat.of ℤ ℤ ⟶ J)
    (r : J ⟶ ModuleCat.of ℤ ℤ) (h : i ≫ r = 𝟙 _) : False := by
  let u : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have : Mono u := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    simp [u] at hab
    exact hab
  let ψ := Injective.factorThru i u
  have hψ : u ≫ ψ = i := Injective.comp_factorThru i u
  have h1 : r.hom (i.hom 1) = 1 := by
    have := congrArg (fun f => f.hom (1 : ℤ)) h
    simpa using this
  have h2 : i.hom 1 = (2 : ℤ) • ψ.hom 1 := by
    rw [← hψ]
    simp [u]
    rw [← map_zsmul]
    simp
  rw [h2, map_zsmul] at h1
  simp at h1
  omega

abbrev X0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

noncomputable abbrev Rz : InjectiveResolution X0 := injectiveResolution X0

noncomputable abbrev Mc : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj X0

noncomputable abbrev Ec : CochainComplex (ModuleCat.{0} ℤ) ℤ := Rz.cochainComplex

noncomputable abbrev fc : Mc ⟶ Ec := Rz.ι'

noncomputable abbrev Ic : CochainComplex (ModuleCat.{0} ℤ) ℤ := mappingCone fc

lemma Mc_zero (j : ℤ) (hj : j ≠ 0) : IsZero (Mc.X j) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hj

lemma Ec_zero (j : ℤ) (hj : j < 0) : IsZero (Ec.X j) :=
  CochainComplex.isZero_of_isStrictlyGE Ec 0 j (by omega)

lemma Ic_zero (j : ℤ) (hj : j < -1) : IsZero (Ic.X j) := by
  rw [mappingCone.isZero_X_iff]
  exact ⟨Mc_zero _ (by omega), Ec_zero _ (by omega)⟩

lemma Ic_inj (j : ℤ) (hj : -1 < j) : Injective (Ic.X j) := by
  have : Injective (Mc.X (j + 1)) := (Mc_zero _ (by omega)).injective
  exact Injective.of_iso (homotopyCofiber.XIsoBiprod fc j (j + 1) rfl).symm inferInstance

lemma no_split (g : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj Ec ⟶
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj Mc)
    (hg : (HomotopyCategory.quotient _ _).map fc ≫ g = 𝟙 _) : False := by
  obtain ⟨r, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  rw [← Functor.map_comp, ← (HomotopyCategory.quotient _ _).map_id] at hg
  have H := HomotopyCategory.homotopyOfEq _ _ hg
  have h0 : fc.f 0 ≫ r.f 0 = 𝟙 _ := by
    have hc := H.comm 0
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at hc
    rw [(Mc_zero 1 (by omega)).eq_of_tgt (Mc.d 0 1) 0,
      (Mc_zero (-1) (by omega)).eq_of_tgt (H.hom 0 (-1)) 0] at hc
    simpa using hc
  have e : Mc.X 0 ≅ X0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X0
  apply not_retract (e.inv ≫ fc.f 0) (r.f 0 ≫ e.hom)
  rw [Category.assoc, reassoc_of% h0, e.inv_hom_id]

end OMA.P_mo_408686

open OMA.P_mo_408686 CategoryTheory CategoryTheory.Limits Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_408686.main := by
  intro H
  have hb := H ℤ Ic Mc Ec fc (cone_exact fc) ⟨-1, fun j hj => Ic_zero j hj, fun j hj => Ic_inj j hj⟩
    (fun j hj => Mc_zero j hj) (fun j hj => Ec_zero j hj) (fun j => inferInstance) inferInstance 1
  simp only at hb
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished fc
  have h0 := comp_distTriang_mor_zero₃₁ _ hT
  have hm3 : (CochainComplex.mappingCone.triangleh fc).mor₃ = 0 := by
    apply hb.1
    dsimp only
    exact h0.trans zero_comp.symm
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (𝟙 _) (by simp [hm3]; exact Limits.zero_comp)
  exact no_split g hg.symm
