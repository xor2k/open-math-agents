import OMAStatements.S_mo_178533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178533.main := by
  intro X J A E _ _ _ _ ι o q f ho hcl hq hf
  by_contra h
  push_neg at h
  have hker : AddSubgroup.closure (Set.range ι) ≤ (f.comp q).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    have hx := h x
    rw [ho, map_zero, map_zero] at hx
    simpa [AddMonoidHom.mem_ker] using hx
  rw [hcl] at hker
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨a, rfl⟩ := hf e
  obtain ⟨j, rfl⟩ := hq a
  have hj := hker (AddSubgroup.mem_top j)
  rw [AddMonoidHom.mem_ker] at hj
  exact he hj
