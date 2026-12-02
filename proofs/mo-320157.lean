import OMAStatements.S_mo_320157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hp he
  obtain ⟨_, _, hperm⟩ := hp
  obtain ⟨n, r, h⟩ := hperm e e
  have hf : Function.IsFixedPt T (e, e) := (he e).1
  rw [hf.iterate n] at h
  exact (Prod.mk.inj h).1
