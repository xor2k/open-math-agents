import OMAStatements.S_mo_219360

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have hJ : J = Module.annihilator R (S ⧸ A) := by
    apply SetLike.ext
    intro r
    rw [Module.mem_annihilator]
    change (∀ s : S, algebraMap R S r * s ∈ A) ↔ _
    have hquotient (s : S) : r • A.mkQ s = 0 ↔ algebraMap R S r * s ∈ A := by
      rw [← map_smul, A.mkQ_apply, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    constructor
    · intro hr q
      obtain ⟨s, rfl⟩ := A.mkQ_surjective q
      exact (hquotient s).2 (hr s)
    · intro hr s
      exact (hquotient s).1 (hr (A.mkQ s))
  refine ⟨?_, hJ, ?_⟩
  · intro D
    constructor
    · intro h x hx
      have hxI : ∀ t : S, x * t ∈ A := h hx
      simpa only [mul_one] using hxI 1
    · intro h x hx
      change ∀ t : S, x * t ∈ A
      intro t
      exact h (x * t) (D.mul_mem_right t hx)
  · rw [hJ]
    exact (Module.support_eq_zeroLocus (R := R) (M := S ⧸ A)).symm
