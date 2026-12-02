import OMAStatements.S_mo_357689
import Mathlib

open MvPolynomial OMA.S_mo_357689 in
theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  have hV : Submodule.span K
        ((fun a : Fin n →₀ ℕ => jet orders points (monomial a 1)) ''
          {a | a.sum (fun _ e => e) ≤ d}) =
      (restrictTotalDegree (Fin n) K d).map (jet orders points) := by
    rw [show (fun a : Fin n →₀ ℕ => jet orders points (monomial a 1)) =
      (jet orders points) ∘ (fun a => monomial a 1) from rfl, Set.image_comp,
      Submodule.span_image]
    congr 1
    rw [restrictTotalDegree, restrictSupport_eq_span]
  rw [hV]
  constructor
  · intro h
    have htop : (restrictTotalDegree (Fin n) K d).map (jet orders points) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨p, hp, rfl⟩ := h v
      exact Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 hp)
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · intro h values
    have htop := Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun K).symm)
    have : values ∈ (restrictTotalDegree (Fin n) K d).map (jet orders points) := by
      rw [htop]; trivial
    obtain ⟨p, hp, rfl⟩ := this
    exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, rfl⟩
