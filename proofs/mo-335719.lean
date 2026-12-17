import OMAStatements.S_mo_335719

namespace OMA.S_mo_335719.Proof

private lemma compSeries_iso {H : FiniteLengthHeart} {M M' : H.Obj} {l : List H.Obj}
    (h : CompSeries H M l) (hiso : H.Iso M M') : CompSeries H M' l := by
  cases h with
  | nil hz => exact CompSeries.nil (H.isZero_iso hiso hz)
  | cons hsim hses hcs =>
    exact CompSeries.cons hsim (H.ses_iso (H.iso_refl _) hiso (H.iso_refl _) hses) hcs

private lemma isSimple_iso {H : FiniteLengthHeart} {S S' : H.Obj}
    (hsim : IsSimple H S) (hiso : H.Iso S S') : IsSimple H S' := by
  refine ⟨fun hz => hsim.1 (H.isZero_iso (H.iso_symm hiso) hz), fun A C hses => ?_⟩
  exact hsim.2 A C (H.ses_iso (H.iso_refl A) (H.iso_symm hiso) (H.iso_refl C) hses)

private lemma compSeries_mem_simple {H : FiniteLengthHeart} {M : H.Obj} {l : List H.Obj}
    (h : CompSeries H M l) : ∀ {S}, List.Mem S l → IsSimple H S := by
  induction h with
  | nil _ =>
    intro S hmem
    cases hmem
  | cons hsim _ _ ih =>
    intro S hmem
    cases hmem with
    | head => exact hsim
    | tail _ hmem' => exact ih hmem'

private lemma isIrredSubquotient_simple {H : FiniteLengthHeart} {M S : H.Obj}
    (h : IsIrredSubquotient H M S) : IsSimple H S := by
  rcases h with ⟨l, hcs, S', hmem, hiso⟩
  exact isSimple_iso (compSeries_mem_simple hcs hmem) hiso

private lemma isPervSubquot_simple {D : PerverseDerived} {K : D.DObj} {S : D.heart.Obj}
    (h : IsPervSubquot D K S) : IsSimple D.heart S := by
  rcases h with ⟨_, hirr⟩
  exact isIrredSubquotient_simple hirr

private lemma openRestriction_supp_iso {DX DU : PerverseDerived} (R : OpenRestriction DX DU)
    {A B : DX.heart.Obj} (hiso : DX.heart.Iso A B) :
    R.SupportedOnComplement A ↔ R.SupportedOnComplement B := by
  rw [← R.zero_iff_supp, ← R.zero_iff_supp]
  exact ⟨DU.heart.isZero_iso (R.map_iso hiso),
    DU.heart.isZero_iso (DU.heart.iso_symm (R.map_iso hiso))⟩

private lemma openRestriction_simple {DX DU : PerverseDerived} (R : OpenRestriction DX DU)
    {S : DX.heart.Obj} (hsim : IsSimple DX.heart S) (hnsupp : ¬ R.SupportedOnComplement S) :
    IsSimple DU.heart (R.jStar S) := by
  refine ⟨fun hz => hnsupp ((R.zero_iff_supp S).mp hz), fun A' C' hses => ?_⟩
  rcases R.lift_ses S A' C' hses with ⟨A, C, hsesX, hisoA, hisoC⟩
  rcases hsim.2 A C hsesX with hzA | hzC
  · left
    exact DU.heart.isZero_iso hisoA ((R.zero_iff_supp A).mpr (R.supp_of_zero A hzA))
  · right
    exact DU.heart.isZero_iso hisoC ((R.zero_iff_supp C).mpr (R.supp_of_zero C hzC))

private lemma openRestriction_compSeries {DX DU : PerverseDerived} (R : OpenRestriction DX DU)
    {M : DX.heart.Obj} {l : List DX.heart.Obj} (hcs : CompSeries DX.heart M l) :
    ∃ l' : List DU.heart.Obj, CompSeries DU.heart (R.jStar M) l' ∧
      ∀ T, HasFactor DU.heart l' T ↔
        ∃ S, List.Mem S l ∧ ¬ R.SupportedOnComplement S ∧ DU.heart.Iso (R.jStar S) T := by
  induction hcs with
  | nil hz =>
    refine ⟨[], CompSeries.nil ((R.zero_iff_supp _).mpr (R.supp_of_zero _ hz)), fun T => ?_⟩
    constructor
    · rintro ⟨_, hmem, _⟩
      cases hmem
    · rintro ⟨_, hmem, _, _⟩
      cases hmem
  | @cons A M S l hsim hses _ ih =>
    rcases ih with ⟨l', hcs', hfac'⟩
    by_cases hsupp : R.SupportedOnComplement S
    · have hzS : DU.heart.IsZero (R.jStar S) := (R.zero_iff_supp S).mpr hsupp
      have hisoAM : DU.heart.Iso (R.jStar A) (R.jStar M) :=
        DU.heart.ses_zero_right (R.exact hses) hzS
      refine ⟨l', compSeries_iso hcs' hisoAM, fun T => ?_⟩
      rw [hfac']
      constructor
      · rintro ⟨S', hmem, hns, hiso⟩
        exact ⟨S', List.Mem.tail S hmem, hns, hiso⟩
      · rintro ⟨S', hmem, hns, hiso⟩
        cases hmem with
        | head => exact absurd hsupp hns
        | tail _ hmem' => exact ⟨S', hmem', hns, hiso⟩
    · have hsimU : IsSimple DU.heart (R.jStar S) := openRestriction_simple R hsim hsupp
      refine ⟨R.jStar S :: l', CompSeries.cons hsimU (R.exact hses) hcs', fun T => ?_⟩
      constructor
      · rintro ⟨T', hmem, hiso⟩
        cases hmem with
        | head => exact ⟨S, List.Mem.head l, hsupp, hiso⟩
        | tail _ hmem' =>
          rcases (hfac' T).mp ⟨T', hmem', hiso⟩ with ⟨S', hmemS, hns, hisoS⟩
          exact ⟨S', List.Mem.tail S hmemS, hns, hisoS⟩
      · rintro ⟨S', hmem, hns, hiso⟩
        cases hmem with
        | head => exact ⟨R.jStar S, List.Mem.head l', hiso⟩
        | tail _ hmem' =>
          rcases (hfac' T).mpr ⟨S', hmem', hns, hiso⟩ with ⟨T', hmemT, hisoT⟩
          exact ⟨T', List.Mem.tail (R.jStar S) hmemT, hisoT⟩

private lemma openRestriction_main (DX DU : PerverseDerived) (R : OpenRestriction DX DU)
    (K : DX.DObj) :
    (∀ S, IsPervSubquot DX K S →
      (DU.heart.IsZero (R.jStar S) ↔ R.SupportedOnComplement S)) ∧
    (∀ S, IsPervSubquot DX K S → ¬ R.SupportedOnComplement S →
      IsPervSubquot DU (R.jStarD K) (R.jStar S)) ∧
    (∀ T, IsPervSubquot DU (R.jStarD K) T →
      ∃ S, IsPervSubquot DX K S ∧ ¬ R.SupportedOnComplement S ∧
        DU.heart.Iso (R.jStar S) T) ∧
    (∀ S₁ S₂, IsPervSubquot DX K S₁ → IsPervSubquot DX K S₂ →
      ¬ R.SupportedOnComplement S₁ → ¬ R.SupportedOnComplement S₂ →
      (DU.heart.Iso (R.jStar S₁) (R.jStar S₂) ↔ DX.heart.Iso S₁ S₂)) := by
  refine ⟨fun S _ => R.zero_iff_supp S, ?_, ?_, ?_⟩
  · intro S ⟨k, l, hcs, S', hmem, hiso⟩ hnsupp
    rcases openRestriction_compSeries R hcs with ⟨l', hcs', hfac'⟩
    refine ⟨k, l', compSeries_iso hcs' (R.t_exact k K), (hfac' (R.jStar S)).mpr ?_⟩
    exact ⟨S', hmem, fun hs => hnsupp ((openRestriction_supp_iso R hiso).mp hs), R.map_iso hiso⟩
  · intro T ⟨k, l₁, hcs₁, hfac₁⟩
    rcases DX.finiteLength.1 (DX.pH k K) with ⟨l, hcs⟩
    rcases openRestriction_compSeries R hcs with ⟨l', hcs', hfac'⟩
    have hcsU : CompSeries DU.heart (DU.pH k (R.jStarD K)) l' :=
      compSeries_iso hcs' (R.t_exact k K)
    have hfacU : HasFactor DU.heart l' T :=
      (DU.finiteLength.2 (DU.pH k (R.jStarD K)) l₁ l' hcs₁ hcsU T).mp hfac₁
    rcases (hfac' T).mp hfacU with ⟨S, hmem, hnsupp, hiso⟩
    exact ⟨S, ⟨k, l, hcs, S, hmem, DX.heart.iso_refl S⟩, hnsupp, hiso⟩
  · intro S₁ S₂ hS₁ hS₂ hns₁ hns₂
    exact ⟨R.ic_unique S₁ S₂ (isPervSubquot_simple hS₁) (isPervSubquot_simple hS₂) hns₁ hns₂,
      R.map_iso⟩

private def fourierToOpenRestriction {DE DEdual : PerverseDerived}
    (FT : FourierTransform DE DEdual) : OpenRestriction DE DEdual where
  SupportedOnComplement := DE.heart.IsZero
  jStarD := FT.F_D
  jStar := FT.F
  t_exact := FT.t_exact
  map_iso := FT.F_iso
  exact := FT.F_exact
  zero_iff_supp M :=
    ⟨fun hz => DE.heart.isZero_iso (FT.Finv_F M) (FT.Finv_zero (FT.F M) hz),
      FT.F_zero M⟩
  supp_of_zero _ hz := hz
  lift_ses M A' C' hses :=
    ⟨FT.Finv A', FT.Finv C',
      DE.heart.ses_iso (DE.heart.iso_refl _) (FT.Finv_F M) (DE.heart.iso_refl _)
        (FT.Finv_exact hses),
      FT.F_Finv A', FT.F_Finv C'⟩
  ic_unique S₁ S₂ _ _ _ _ hiso :=
    DE.heart.iso_trans (DE.heart.iso_symm (FT.Finv_F S₁))
      (DE.heart.iso_trans (FT.Finv_iso hiso) (FT.Finv_F S₂))

end OMA.S_mo_335719.Proof

theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  refine ⟨OMA.S_mo_335719.Proof.openRestriction_main, fun DE DEdual FT K => ?_⟩
  let R := OMA.S_mo_335719.Proof.fourierToOpenRestriction FT
  have hR := OMA.S_mo_335719.Proof.openRestriction_main DE DEdual R K
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    exact hR.2.1 S hS (OMA.S_mo_335719.Proof.isPervSubquot_simple hS).1
  · intro T hT
    rcases hR.2.2.1 T hT with ⟨S, hS, _, hiso⟩
    exact ⟨S, hS, hiso⟩
  · intro S₁ S₂ hS₁ hS₂
    exact hR.2.2.2 S₁ S₂ hS₁ hS₂
      (OMA.S_mo_335719.Proof.isPervSubquot_simple hS₁).1
      (OMA.S_mo_335719.Proof.isPervSubquot_simple hS₂).1
