import OMAStatements.S_mo_515596

open Encodable Denumerable
open Nat.Partrec (Code)

theorem OMA.solution : type_of% @OMA.S_mo_515596.main := by
  intro n
  rintro ⟨decHalts, hdec⟩
  -- Hardwire the encoded program as its own input.
  let selfApply (x : ℕ) : Code := Code.comp (ofNat Code x) (Code.const x)
  have hself : Computable selfApply :=
    Code.primrec₂_comp.to_comp.comp (Computable.ofNat Code) Code.primrec_const.to_comp
  let run (x : ℕ) : Part ℕ :=
    cond (@decide _ (decHalts (selfApply x))) Part.none (Part.some 0)
  have hrun : Partrec run :=
    Partrec.cond (hdec.comp hself) Partrec.none (Computable.const 0).partrec
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hrun)
  have hdiag : (selfApply (encode c)).eval n = run (encode c) := by
    change (Code.comp (ofNat Code (encode c)) (Code.const (encode c))).eval n = _
    simp only [ofNat_encode, Code.eval, Code.eval_const, Part.bind_eq_bind,
      Part.bind_some, hc]
  by_cases h : ((selfApply (encode c)).eval n).Dom
  · have he : (selfApply (encode c)).eval n = Part.none := by
      simpa [run, h] using hdiag
    exact Part.not_none_dom (he ▸ h)
  · have he : (selfApply (encode c)).eval n = Part.some 0 := by
      simpa [run, h] using hdiag
    exact h (he.symm ▸ Part.some_dom 0)
