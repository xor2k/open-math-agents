import OMAStatements.S_mo_370016
import Mathlib

open CategoryTheory Limits ZeroObject
open OMA.S_mo_370016

private theorem coneQuasiIso {R : Type} [Ring R]
    {A A' B B' : ModuleCat.{0} R}
    {u : A ⟶ B} {u' : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (hcomm : u ≫ g = f ≫ u') (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ φ : CochainComplex.mappingCone (twoTermHom hcomm) ⟶
        twoTermComplex (cokerDifferential hcomm), QuasiIso φ := by
  -- The degreewise cokernel maps give a short exact sequence of complexes.
  let p : twoTermComplex u' ⟶ twoTermComplex (cokerDifferential hcomm) :=
    twoTermHom (f := cokernel.π f) (g := cokernel.π g) (by simp [cokerDifferential])
  have hp : twoTermHom hcomm ≫ p = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    match i with
    | 0 => exact cokernel.condition f
    | 1 => exact cokernel.condition g
    | Int.ofNat (_ + 2) | Int.negSucc _ =>
      change 0 ≫ 0 = 0
      simp
  let S := ShortComplex.mk (twoTermHom hcomm) p hp
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    match i with
    | 0 =>
      change (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact
      have : Mono f := (ModuleCat.mono_iff_injective f).2 hf
      exact ⟨ShortComplex.exact_cokernel f⟩
    | 1 =>
      change (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)).ShortExact
      have : Mono g := (ModuleCat.mono_iff_injective g).2 hg
      exact ⟨ShortComplex.exact_cokernel g⟩
    | Int.ofNat (_ + 2) | Int.negSucc _ =>
      exact ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _))
        ((isZero_zero _).mono _) ((isZero_zero _).epi _)
  exact ⟨CochainComplex.mappingCone.descShortComplex S,
    CochainComplex.mappingCone.quasiIso_descShortComplex hS⟩

theorem OMA.solution : type_of% @OMA.S_mo_370016.main := by
  constructor
  · intro R _ A A' B B' u u' f g hcomm hf hg
    exact coneQuasiIso hcomm hf hg
  · let A := ModuleCat.of ℤ ℤ
    let Z : ModuleCat ℤ := 0
    let u : A ⟶ Z := 0
    let z : Z ⟶ Z := 0
    have hcomm : u ≫ z = u ≫ z := rfl
    let h := twoTermHom (u := u) (u' := z) (f := u) (g := z) hcomm
    let K := CochainComplex.mappingCone h
    let Q := twoTermComplex (cokerDifferential (u := u) (u' := z) (f := u) (g := z) hcomm)
    refine ⟨ℤ, inferInstance, A, Z, Z, Z, u, z, u, z, hcomm, -1, ?_⟩
    change ¬ Nonempty (K.homology (-1) ≅ Q.homology (-1))
    have hQX : IsZero (Q.X (-1)) := by
      change IsZero (0 : ModuleCat ℤ)
      exact isZero_zero _
    have hQ : IsZero (Q.homology (-1)) :=
      (HomologicalComplex.ExactAt.of_isZero hQX).isZero_homology
    -- In degree `-1` the cone has term `ℤ`, with zero terms on both sides.
    have hprev : IsZero (K.X (-2)) :=
      (CochainComplex.mappingCone.isZero_X_iff h (-2)).2 ⟨isZero_zero _, isZero_zero _⟩
    have hnext : IsZero (K.X 0) :=
      (CochainComplex.mappingCone.isZero_X_iff h 0).2 ⟨isZero_zero _, isZero_zero _⟩
    let e : K.homology (-1) ≅ A :=
      (K.isoHomologyπ (-2) (-1) (by norm_num [CochainComplex.prev])
        (hprev.eq_of_src _ _)).symm ≪≫
        K.iCyclesIso (-1) 0 (by norm_num [CochainComplex.next]) (hnext.eq_of_tgt _ _) ≪≫
        HomologicalComplex.homotopyCofiber.XIsoBiprod h (-1) 0
          (ComplexShape.up_mk _ _ (by norm_num)) ≪≫
        (isoBiprodZero (isZero_zero (ModuleCat ℤ))).symm
    rintro ⟨eQ⟩
    have hA : IsZero A := hQ.of_iso (e.symm ≪≫ eQ)
    exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.mp hA).elim (0 : ℤ) 1)
