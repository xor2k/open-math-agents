import OMAStatements.S_mo_286234

open Function OMA.S_mo_286234

/-- A periodic point belongs to the orbit of another periodic point exactly when their
orbits coincide, adapted from `fibers` in proofs/oeis-a060164.lean. -/
private theorem orbit_eq_iff_mem {f : ℕ+ → ℕ+} {x y : ℕ+}
    (hx : x ∈ periodicPts f) (hy : y ∈ periodicPts f) :
    periodicOrbit f y = periodicOrbit f x ↔ y ∈ periodicOrbit f x := by
  constructor
  · intro h
    rw [← h]
    exact self_mem_periodicOrbit hy
  · intro h
    obtain ⟨j, rfl⟩ := (mem_periodicOrbit_iff hx).mp h
    exact periodicOrbit_apply_iterate_eq hx j

/-- Choosing a base point on each orbit labels its points by their iterate indices. -/
theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  classical
  intro f n hn
  let Points := {x : ℕ+ // minimalPeriod f x = n}
  let orbit (x : Points) : InvariantOrbits f n := ⟨periodicOrbit f x.val, ⟨x, rfl⟩⟩
  have periodic (x : Points) : x.val ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (x.property.symm ▸ hn)
  have fiber (c : InvariantOrbits f n) : Fin n ≃ {y : Points // orbit y = c} := by
    let x : Points := Classical.choose c.property
    have hOrbit : orbit x = c := Subtype.ext (Classical.choose_spec c.property)
    have hReturn : IsPeriodicPt f n x.val := by
      simpa only [x.property] using isPeriodicPt_minimalPeriod f x.val
    let point (i : Fin n) : Points :=
      ⟨f^[i.val] x.val, (minimalPeriod_apply_iterate (periodic x) i.val).trans x.property⟩
    let position (i : Fin n) : {y : Points // orbit y = c} :=
      ⟨point i, (Subtype.ext (periodicOrbit_apply_iterate_eq (periodic x) i.val)).trans hOrbit⟩
    refine Equiv.ofBijective position ⟨?_, ?_⟩
    · intro i j hij
      have h : f^[i.val] x.val = f^[j.val] x.val :=
        congrArg (fun y => y.val.val) hij
      apply Fin.ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (x.property.symm ▸ i.isLt) (x.property.symm ▸ j.isLt)).mp h
    · intro y
      have h : periodicOrbit f y.val.val = periodicOrbit f x.val :=
        congrArg Subtype.val (y.property.trans hOrbit.symm)
      have hy := (orbit_eq_iff_mem (periodic x) (periodic y.val)).mp h
      obtain ⟨j, hj⟩ := (mem_periodicOrbit_iff (periodic x)).mp hy
      refine ⟨⟨j % n, Nat.mod_lt j hn⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact (hReturn.iterate_mod_apply j).trans hj
  exact ⟨(Equiv.sigmaFiberEquiv orbit).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun c => (fiber c).symm)⟩
