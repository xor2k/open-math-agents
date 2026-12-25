import OMAStatements.S_mo_407500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407500.main := by
  intro u x hu hx
  subst hu hx
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp only [OMA.S_mo_407500.fuse, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [OMA.S_mo_407500.fuse, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩
    simp [OMA.S_mo_407500.fuse]
  · rfl
  · rfl
  · rintro ⟨⟨a, b⟩, h⟩
    simp [OMA.S_mo_407500.fuse] at h
