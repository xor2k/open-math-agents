import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective hinj I g
    exact ⟨h, fun x => hh x x.property⟩
  · intro hF r hr m
    let e := LinearEquiv.toSpanNonzeroSingleton R R r hr
    let g := (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
    obtain ⟨h, hh⟩ := hF (Ideal.span {r}) (Submodule.fg_span_singleton r) g
    refine ⟨h 1, ?_⟩
    calc
      r • h 1 = h (↑(e 1) : R) := by
        rw [← map_smul]
        simp [e, smul_eq_mul]
      _ = g (e 1) := hh (e 1)
      _ = m := by simp [g]
  · intro hpid hD
    refine Module.Baer.injective ?_
    intro I g
    have : I.IsPrincipal := hpid.principal I
    obtain ⟨r, rfl⟩ := Submodule.IsPrincipal.principal I
    let generator : Ideal.span {r} := ⟨r, Ideal.subset_span (Set.mem_singleton r)⟩
    have hvalue : ∃ m : M, r • m = g generator := by
      by_cases hr : r = 0
      · have hg : generator = 0 := Subtype.ext hr
        exact ⟨0, by rw [hg, map_zero, smul_zero]⟩
      · exact hD r hr (g generator)
    obtain ⟨m, hm⟩ := hvalue
    refine ⟨LinearMap.toSpanSingleton R M m, ?_⟩
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (a * r) • m = g (a • generator)
    rw [map_smul, ← hm, smul_smul]
