import OMAStatements.S_mo_364408
import Mathlib

namespace OMA.P_mo_364408

universe u

/-- A submodule is the supremum of the lines it contains. -/
lemma sSup_lines {M : Type u} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M) :
    sSup {W : Submodule ℂ M | W ≤ N ∧ Module.finrank ℂ W = 1} = N := by
  apply le_antisymm
  · exact sSup_le fun W hW => hW.1
  · intro v hv
    by_cases h0 : v = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hmem : Submodule.span ℂ ({v} : Set M) ∈
          {W : Submodule ℂ M | W ≤ N ∧ Module.finrank ℂ W = 1} :=
        ⟨(Submodule.span_singleton_le_iff_mem v N).2 hv, finrank_span_singleton h0⟩
      exact le_sSup hmem (Submodule.mem_span_singleton_self v)

/-- A submodule is the supremum of the lines through the vectors of a basis of it. -/
lemma eq_iSup_basis {M : Type u} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M)
    {ι : Type} (b : Module.Basis ι ℂ N) :
    N = ⨆ i, Submodule.span ℂ ({(b i : M)} : Set M) := by
  have h1 : Submodule.map N.subtype (Submodule.span ℂ (Set.range b)) = N := by
    rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [Submodule.map_span, ← Set.range_comp] at h1
  rw [← Submodule.span_range_eq_iSup]
  exact h1.symm

lemma indep_basis {M : Type u} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M)
    {ι : Type} (b : Module.Basis ι ℂ N) :
    iSupIndep fun i => Submodule.span ℂ ({(b i : M)} : Set M) := by
  have h : LinearIndependent ℂ (fun i => (b i : M)) :=
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  exact h.iSupIndep_span_singleton

end OMA.P_mo_364408

theorem OMA.solution : type_of% @OMA.S_mo_364408.main := by
  intro E _ _ _ G _ _hG M _ _ ρ k b
  exact ⟨OMA.P_mo_364408.sSup_lines _, OMA.P_mo_364408.eq_iSup_basis _ b,
    OMA.P_mo_364408.indep_basis _ b⟩
