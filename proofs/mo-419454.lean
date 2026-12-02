import OMAStatements.S_mo_419454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_419454.I
    rw [Ideal.mem_span_singleton]
    exact ⟨1, by ext <;> simp⟩
  · simp [Zsqrtd.norm]
  · unfold OMA.S_mo_419454.I
    rw [Ideal.mem_span_singleton]
    rintro ⟨w, hw⟩
    have h := congrArg Zsqrtd.norm hw
    have e1 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by simp [Zsqrtd.norm]
    have e2 : Zsqrtd.norm ((Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) : GaussianInt) - (Zsqrtd.norm (1 : GaussianInt) : GaussianInt)) = 144 := by
      simp [Zsqrtd.norm]
    rw [e2, Zsqrtd.norm_mul, e1] at h
    omega
