import OMAStatements.S_mo_74725

open OMA.S_mo_74725
open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_74725.main := by
  intro X S f s x
  let i : f.fiber s ⟶ X := f.fiberι s
  let g := i.residueFieldMap x
  change IsIso g
  have hstalk : Function.Surjective (i.stalkMap x).hom :=
    (f.fiberι s).stalkMap_surjective x
  have hsurj : Function.Surjective g.hom := by
    intro b
    obtain ⟨c, hc⟩ := (f.fiber s).residue_surjective x b
    obtain ⟨a, ha⟩ := hstalk c
    refine ⟨(X.residue (i x)).hom a, ?_⟩
    have h := congrArg
      (fun k : X.presheaf.stalk (i x) ⟶ (f.fiber s).residueField x => k.hom a)
      (Scheme.residue_residueFieldMap i x)
    change g.hom ((X.residue (i x)).hom a) =
      ((f.fiber s).residue x).hom ((i.stalkMap x).hom a) at h
    rw [ha] at h
    exact h.trans hc
  have hg : Function.Bijective g.hom := ⟨RingHom.injective g.hom, hsurj⟩
  let e := RingEquiv.ofBijective g.hom hg
  have he : e.toCommRingCatIso.hom = g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change e a = g.hom a
    exact congrFun (RingEquiv.coe_ofBijective g.hom hg) a
  rw [← he]
  infer_instance
