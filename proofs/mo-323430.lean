import OMAStatements.S_mo_323430
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Finiteness.Defs

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro h
  have : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr h
  have : Countable (ℕ → ℤ) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℤ)
  obtain ⟨n, hn⟩ := hf (fun i => f i i + 1)
  have he : f n n = f n n + 1 := congrFun hn n
  omega
