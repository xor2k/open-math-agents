import OMAStatements.S_mo_513229
import Mathlib

open OMA.S_mo_513229 in
theorem OMA.solution : type_of% @OMA.S_mo_513229.main := by
  intro n m g hg
  refine ⟨⟨fun c p => (g p.1, c * p.2), ?_, ?_⟩, ⟨fun p => g p.1, ?_, fun x => rfl⟩, ?_⟩
  · intro c hc
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact ((hg.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    · intro p hp
      exact mul_nonneg hc.le hp
    · intro x
      simp
    · intro x
      simp
  · intro a _ b _ hab
    have h1 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Half n := by
      simp [Half]
    have h := congrArg Prod.snd (congrFun hab ⟨_, h1⟩)
    simpa [Set.restrict] using h
  · exact (hg.comp contDiff_fst).contDiffOn
  · intro k f f' hf hf'
    have key : ∀ x, f (x, 0) = ((f (x, 0)).1, 0) := fun x => Prod.ext rfl (hf.2.2 x)
    refine ⟨⟨hf'.1.comp hf.1 hf.2.1, hf'.2.1.comp hf.2.1, ?_⟩, ?_⟩
    · intro x
      rw [Function.comp_apply, key x]
      exact hf'.2.2 _
    · intro x
      rw [Function.comp_apply, ← key x]
