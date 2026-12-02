import OMAStatements.S_mo_471474

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_471474.main := by
  classical
  intro M hM I U x
  induction x using Germ.inductionOn with
  | h f =>
    let bound (i : I) := insert (f i).val (f i).val
    let toGerm (g : ∀ i, bound i) : (U : Filter I).Germ M :=
      Germ.ofFun fun i => ⟨(g i).val, by
        rcases ZFSet.mem_insert_iff.mp (g i).property with heq | hmem
        · exact heq.symm ▸ (f i).property
        · exact hM (f i).val (f i).property (g i).val hmem⟩
    apply small_subset (s := Set.range toGerm)
    intro y hy
    induction y using Germ.inductionOn with
    | h g =>
      have hmem : ∀ᶠ i in (U : Filter I), (g i).val ∈ (f i).val :=
        Germ.liftRel_coe.mp hy
      let patched (i : I) : bound i :=
        if hi : (g i).val ∈ (f i).val then
          ⟨(g i).val, ZFSet.mem_insert_of_mem _ hi⟩
        else ⟨(f i).val, ZFSet.mem_insert _ _⟩
      refine ⟨patched, Germ.coe_eq.mpr (hmem.mono fun i hi => ?_)⟩
      apply Subtype.ext
      change (patched i).val = (g i).val
      simp [patched, hi]
