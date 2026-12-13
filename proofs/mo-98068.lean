import OMAStatements.S_mo_98068
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary

namespace OMA.Mo98068

private theorem semisimple_iff (R : Type) [CommRing R] :
    OMA.S_mo_98068.IsSemisimpleRing R ↔ IsSemisimpleRing R := by
  change _ ↔ IsSemisimpleModule R R
  rw [isSemisimpleModule_iff]
  constructor
  · intro h
    constructor
    intro I
    obtain ⟨J, hIJ, hIJ'⟩ := h I
    exact ⟨J, ⟨disjoint_iff_inf_le.mpr hIJ.le, codisjoint_iff_le_sup.mpr hIJ'.ge⟩⟩
  · intro h I
    have : ComplementedLattice (Submodule R R) := h
    obtain ⟨J, hIJ⟩ := exists_isCompl I
    exact ⟨J, hIJ.inf_eq_bot, hIJ.sup_eq_top⟩

end OMA.Mo98068

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  have reduced (R : Type) [CommRing R] (h : OMA.S_mo_98068.IsSemisimpleRing R) :
      IsReduced R := by
    have : IsSemisimpleRing R := (Mo98068.semisimple_iff R).mp h
    infer_instance
  refine ⟨fun R _ h => reduced R h, ?_⟩
  intro k R _ _ _ _
  refine ⟨reduced R, fun h => (Mo98068.semisimple_iff R).mpr ?_⟩
  have : IsReduced R := h
  have : IsArtinianRing R := isArtinian_of_tower k (inferInstance : IsArtinian k R)
  apply (IsArtinian.isSemisimpleModule_iff_jacobson R R).mpr
  change Ring.jacobson R = ⊥
  rw [← Ideal.jacobson_bot, IsArtinianRing.jacobson_eq_radical]
  exact (nilradical_eq_bot_iff (R := R)).mpr h
