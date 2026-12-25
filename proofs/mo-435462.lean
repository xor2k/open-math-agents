import OMAStatements.S_mo_435462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435462.main := by
  intro V G P _ _ G_v P_v X_v _ _ α β σ_v
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro X σ loc hsq x
    exact ⟨σ x, fun v ↦ hsq x v⟩
  · intro Q _ Q_v Y_v _ β' τ_v g g_v f_v hgβ hτf pts ⟨s, hs⟩
    refine ⟨g.comp s, fun v ↦ ?_⟩
    rw [MonoidHom.comp_assoc, hs v, ← MonoidHom.comp_assoc, hgβ v,
      MonoidHom.comp_assoc, hτf v (pts v)]
  · intro Q _ π
    refine ⟨fun pts ⟨s, hs⟩ ↦ ⟨π.comp s, fun v ↦ by
      rw [MonoidHom.comp_assoc, hs v, MonoidHom.comp_assoc]⟩, fun e hπ ↦ ?_⟩
    subst hπ
    ext pts
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨e.toMonoidHom.comp s, fun v ↦ by
        rw [MonoidHom.comp_assoc, hs v, MonoidHom.comp_assoc]⟩
    · rintro ⟨t, ht⟩
      refine ⟨e.symm.toMonoidHom.comp t, fun v ↦ ?_⟩
      rw [MonoidHom.comp_assoc, ht v]
      ext x
      simp
