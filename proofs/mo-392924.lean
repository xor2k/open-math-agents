import OMAStatements.S_mo_392924

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392924.main := by
  intro K _ _ f t y hstabilizer hseparation
  let value := MvPolynomial.aeval (R := K) (fun r : f.rootSet f.SplittingField => r.val)
  let L := IntermediateField.adjoin K ({value t} : Set f.SplittingField)
  let : IsGalois K f.SplittingField := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  change value y ∈ L
  have ht : value t ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  rw [← IsGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro g hg
  let σ : Equiv.Perm (f.rootSet f.SplittingField) := MulAction.toPerm g
  have heval (p : MvPolynomial (f.rootSet f.SplittingField) K) :
      g (value p) = value (MvPolynomial.rename σ p) := by
    change g.toAlgHom (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ (MvPolynomial.rename σ p)
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
    rfl
  have hgt : g (value t) = value t :=
    (IntermediateField.mem_fixingSubgroup_iff L g).mp hg _ ht
  have hσt : MvPolynomial.rename σ t = t :=
    hseparation σ ((heval t).symm.trans hgt)
  rw [heval, hstabilizer σ hσt]
