import OMAStatements.S_mo_452134
open OMA.S_mo_452134
open CategoryTheory CategoryTheory.Limits

def sectionValue (b : Bool) (i : Fin 2) : D i := by
  unfold D
  split
  · exact PUnit.unit
  · exact b

lemma sectionValue_transport (b : Bool) {i j : Fin 2} (p : i = j) :
    p ▸ sectionValue b i = sectionValue b j := by
  cases p
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_452134.main := by
  intro X e r h he c hc hunit
  obtain ⟨eqv⟩ := hunit
  let cone (b : Bool) : Cone X :=
    { pt := PUnit
      π :=
        { app := fun n => ↾fun _ => (e n).symm (fun s => sectionValue b (last s))
          naturality := by
            intro m n f
            ext u
            change (e n).symm (fun s => sectionValue b (last s)) =
              X.map f ((e m).symm (fun s => sectionValue b (last s)))
            apply (e n).injective
            funext s
            rw [he]
            simp only [Equiv.apply_symm_apply]
            exact (sectionValue_transport b (h f s)).symm } }
  let n : SimplexCategory := SimplexCategory.mk 0
  let s : Str n :=
    { toFun := fun _ => 1
      monotone' := fun _ _ _ => le_rfl }
  have hlift (b : Bool) :
      c.π.app n (hc.lift (cone b) PUnit.unit) =
        (e n).symm (fun t => sectionValue b (last t)) := by
    change _ = (cone b).π.app n PUnit.unit
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun k => k PUnit.unit) (hc.fac (cone b) n)
  have heq : hc.lift (cone false) PUnit.unit = hc.lift (cone true) PUnit.unit :=
    eqv.injective (Subsingleton.elim _ _)
  have hs := congrArg (fun x => e n x s)
    ((hlift false).symm.trans ((congrArg (fun x => c.π.app n x) heq).trans (hlift true)))
  simp only [Equiv.apply_symm_apply] at hs
  change false = true at hs
  cases hs
