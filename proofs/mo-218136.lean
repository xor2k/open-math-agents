import OMAStatements.S_mo_218136

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_218136

theorem OMA.solution : type_of% @OMA.S_mo_218136.main := by
  intro C _ W₁ W₂ _ _ α _ _ _ _ r M _ _ _ _ X
  let hInitial (d : C) : IsInitial ((⊥_ (C ⥤ M)).obj d) :=
    initialIsInitial.isInitialObj ((evaluation C M).obj d) _
  let hTerminal (d : C) : IsTerminal ((⊤_ (C ⥤ M)).obj d) :=
    terminalIsTerminal.isTerminalObj ((evaluation C M).obj d) _
  have (c : C) : IsIso (latchingMap r (⊥_ (C ⥤ M)) c) := by
    let h : IsColimit (latchingCocone r (⊥_ (C ⥤ M)) c) :=
      { desc := fun s => (hInitial c).to s.pt
        fac := fun _ j => (hInitial ((latchingForget r c).obj j)).hom_ext _ _
        uniq := fun _ _ _ => (hInitial c).hom_ext _ _ }
    change IsIso (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h).hom
    infer_instance
  have (c : C) : IsIso (matchingMap r (⊤_ (C ⥤ M)) c) := by
    let h : IsLimit (matchingCone r (⊤_ (C ⥤ M)) c) :=
      { lift := fun s => (hTerminal c).from s.pt
        fac := fun _ j => (hTerminal ((matchingForget r c).obj j)).hom_ext _ _
        uniq := fun _ _ _ => (hTerminal c).hom_ext _ _ }
    change IsIso (IsLimit.conePointUniqueUpToIso h (limit.isLimit _)).hom
    infer_instance
  let eL (c : C) : Over.mk (relLatchingMap r (initial.to X) c) ≅
      Over.mk (latchingMap r X c) := by
    refine Iso.symm (Over.isoMk (asIso (pushout.inr
      (latchingMap r (⊥_ (C ⥤ M)) c) (latchingMapHom r (initial.to X) c))) ?_)
    exact pushout.inr_desc _ _ _
  let eM (c : C) : Under.mk (relMatchingMap r (terminal.from X) c) ≅
      Under.mk (matchingMap r X c) := by
    refine Under.isoMk (asIso (pullback.snd
      (matchingMap r (⊤_ (C ⥤ M)) c) (matchingMapHom r (terminal.from X) c))) ?_
    exact pullback.lift_snd _ _ _
  refine ⟨fun c => ⟨eL c⟩, fun c => ⟨eM c⟩, ?_, ?_⟩
  · let := reedyCategoryWithCofibrations r M
    change Cofibration (initial.to X) ↔ _
    rw [cofibration_iff]
    change (∀ c, Cofibration (relLatchingMap r (initial.to X) c)) ↔ _
    refine forall_congr' fun c => ?_
    simp only [cofibration_iff]
    exact (cofibrations M).comma_iso_iff (eL c)
  · let := reedyCategoryWithFibrations r M
    change Fibration (terminal.from X) ↔ _
    rw [fibration_iff]
    change (∀ c, Fibration (relMatchingMap r (terminal.from X) c)) ↔ _
    refine forall_congr' fun c => ?_
    simp only [fibration_iff]
    exact (fibrations M).comma_iso_iff (eM c)
