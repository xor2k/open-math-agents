import OMAReductions.R_mo_289562_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H3

private lemma subsingleton_ext_of_projDim_le {R : Type} [Ring R]
    {M : ModuleCat.{0} R} {n : ℕ} (h : projDim R M ≤ (n : ℕ∞))
    (N : ModuleCat.{0} R) {k : ℕ} (hk : n < k) :
    letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    Subsingleton (Ext.{0} M N k) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  by_contra hns
  have hnt : Nontrivial (Ext.{0} M N k) := not_subsingleton_iff_nontrivial.mp hns
  have hle : (k : ℕ∞) ≤ projDim R M :=
    le_iSup_of_le N (le_iSup_of_le k (le_iSup_of_le hnt le_rfl))
  exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr hk)

private lemma exists_section_of_subsingleton_ext1 {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (h0 : letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
          Subsingleton (Ext.{0} S.X₃ S.X₁ 1)) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hx₃ : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hx₃
  refine ⟨Ext.homEquiv₀ x₂, ?_⟩
  apply Ext.homEquiv₀.symm.injective
  have h1 : Ext.homEquiv₀.symm (Ext.homEquiv₀ x₂ ≫ S.g) =
      (Ext.mk₀ (Ext.homEquiv₀ x₂)).comp (Ext.mk₀ S.g) (add_zero 0) := by
    rw [Ext.mk₀_comp_mk₀]; rfl
  rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
  rfl

private lemma isSemisimpleRing_of_simple_projDim_zero (R : Type) [Ring R]
    (h : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) = 0) :
    IsSemisimpleRing R := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  by_contra hne
  let T : Ideal R := sSup { m : Submodule R R | IsSimpleModule R m }
  have hT : T ≠ ⊤ := hne
  obtain ⟨M, hM, hTM⟩ := Ideal.exists_le_maximal T hT
  have hSimpleQ : IsSimpleModule R (R ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr hM.out
  let S : ShortComplex (ModuleCat.{0} R) :=
    ShortComplex.moduleCatMk M.subtype M.mkQ (by ext x; simp)
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ (Submodule.injective_subtype M)
      (Submodule.mkQ_surjective M)
    change Function.Exact M.subtype M.mkQ
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have hpd0 : projDim R (ModuleCat.of R (R ⧸ M)) ≤ (0 : ℕ∞) := (h (R ⧸ M)).le
  have hsub : letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} S.X₃ S.X₁ 1) :=
    subsingleton_ext_of_projDim_le hpd0 S.X₁ Nat.zero_lt_one
  obtain ⟨sec, hsec⟩ := exists_section_of_subsingleton_ext1 hS hsub
  let f : (R ⧸ M) →ₗ[R] R := sec.hom
  have hsec_comp : ∀ x : R ⧸ M, M.mkQ (f x) = x := fun x =>
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hsec) x
  have hsec_inj : Function.Injective f := fun x y hxy => by
    rw [← hsec_comp x, ← hsec_comp y, hxy]
  have hSimpleRange : IsSimpleModule R (LinearMap.range f) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f hsec_inj).symm
  have hleT : LinearMap.range f ≤ T := le_sSup hSimpleRange
  have hleM : LinearMap.range f ≤ M := hleT.trans hTM
  have hsubQ : Subsingleton (R ⧸ M) := ⟨fun x y => by
    have hx : x = 0 := by
      rw [← hsec_comp x]
      exact (Submodule.Quotient.mk_eq_zero M).mpr (hleM ⟨x, rfl⟩)
    have hy : y = 0 := by
      rw [← hsec_comp y]
      exact (Submodule.Quotient.mk_eq_zero M).mpr (hleM ⟨y, rfl⟩)
    rw [hx, hy]⟩
  have : Nontrivial (R ⧸ M) := IsSimpleModule.nontrivial R (R ⧸ M)
  exact false_of_nontrivial_of_subsingleton (R ⧸ M)

private lemma projDim_eq_zero_of_isSemisimpleRing (R : Type) [Ring R] [IsSemisimpleRing R]
    (M : ModuleCat.{0} R) : projDim R M = 0 := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hProjMod : Module.Projective R M :=
    Module.Projective.of_lifting_property fun f g hf =>
      IsSemisimpleModule.lifting_property f hf g
  have hProj : Projective M := M.projective_of_categoryTheory_projective
  apply le_antisymm _ bot_le
  refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  cases k with
  | zero => exact le_rfl
  | succ m =>
    have hsub : Subsingleton (Ext.{0} M N (m + 1)) := Ext.subsingleton_of_projective M N m
    exact False.elim (false_of_nontrivial_of_subsingleton (Ext.{0} M N (m + 1)))

end OMA.P_mo_289562_R1_H3

open OMA.P_mo_289562_R1_H3

theorem OMA.solution : OMA.R_mo_289562_R1.H3 := by
  intro R _ _ _ h
  have : IsSemisimpleRing R := isSemisimpleRing_of_simple_projDim_zero R h
  apply le_antisymm _ bot_le
  exact iSup_le fun M => (projDim_eq_zero_of_isSemisimpleRing R M).le
