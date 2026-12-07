import OMAStatements.S_mo_80532
import Mathlib

open OMA.S_mo_80532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80532.main) := by
  intro h
  have hA : ∀ e ∈ ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)),
      e.1 ≠ e.2 ∧ e.swap ∉ ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) := by decide
  obtain ⟨-, -, h3⟩ := h 3 {(0,1),(1,2)} hA
  obtain ⟨hiff, hcomp⟩ := h3 2
  have hoff : (∑ v : Fin 3, out ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) v - 1) = 1 := by decide
  obtain ⟨t, ht⟩ := hiff.mpr ⟨{0,2}, by decide, by decide⟩
  have hp : projects (Finset.univ.filter (fun v => Sum.inl v ∈ t)) t := by
    intro v; simp
  have h1 := (hcomp _).2 t hp
  have hc : ∀ s : Finset (Fin 3),
      compensated ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) s ≤ 2 := by decide
  have h2 := hc (Finset.univ.filter (fun v => Sum.inl v ∈ t))
  omega
