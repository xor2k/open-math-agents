import OMAStatements.S_mo_282701
import Mathlib

open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F _ _ _ hyp
  have zero : ∀ y ∈ OMA.S_mo_282701.critical n m U F, ∀ r : Fin n ↪ Fin m,
      OMA.S_mo_282701.minor F r y = 0 := by
    intro y hy r
    unfold OMA.S_mo_282701.minor
    by_contra hne
    have hu : IsUnit ((LinearMap.funLeft ℂ ℂ r).comp (fderiv ℂ F y).toLinearMap) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    apply hy.2
    have hi := (Module.End.isUnit_iff _).mp hu
    exact Function.Injective.of_comp (f := LinearMap.funLeft ℂ ℂ r) hi.1
  rw [discreteTopology_subtype_iff]
  intro x hx
  obtain ⟨rows, D, hD⟩ := hyp x hx
  set G := fun y i => OMA.S_mo_282701.minor F (rows i) y
  have hsrc := (hD.toOpenPartialHomeomorph G).open_source.mem_nhds (hD.mem_toOpenPartialHomeomorph_source)
  rw [← empty_mem_iff_bot, mem_inf_iff]
  refine ⟨_, inter_mem_nhdsWithin _ hsrc, _, mem_principal_self _, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, false_iff, not_and]
  rintro ⟨hne, hy⟩ hyc
  apply hne
  have hinj := (hD.toOpenPartialHomeomorph G).injOn
  apply hinj hy hD.mem_toOpenPartialHomeomorph_source
  show G y = G x
  funext i
  simp only [G, zero y hyc, zero x hx]
