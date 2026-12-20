import OMAStatements.S_mo_450746
import Mathlib

namespace OMA_Helpers
open FirstOrder OMA.S_mo_450746

theorem realize_iff {ι : ℕ → Type} (ops : Operations ι) (n : ℕ) (r : ι n)
    (xs : Fin (n + 1) → Ordinal) (y : Ordinal) :
    (letI := graphStructure ops
    (graphFormula n r).Realize xs (fun _ => y)) ↔ ops n r xs = some y := by
  letI := graphStructure ops
  show ops n r (@Fin.init (n+1) (fun _ => Ordinal) _) = some _ ↔ _
  have h1 : ∀ v : Fin (n + 2) → Ordinal, (∀ i, v (Fin.castSucc i) = xs i) → Fin.init v = xs := by
    intro v hv; funext i; exact hv i
  rw [h1]
  · simp
  · intro i; simp

theorem ex_iff {ι : ℕ → Type} (ops : Operations ι) (n : ℕ) (r : ι n)
    (xs : Fin (n + 1) → Ordinal) :
    (letI := graphStructure ops
    (graphFormula n r).ex.Realize xs Fin.elim0) ↔ ∃ y, ops n r xs = some y := by
  letI := graphStructure ops
  rw [Language.BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rw [← realize_iff]
  apply Iff.of_eq
  congr 1

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  have key : ∀ S : Set Ordinal, OMA.S_mo_450746.OpClosed ops S ↔
        ∀ n r xs, (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S := by
    intro S
    constructor
    · intro h n r xs hx
      cases hop : ops n r xs with
      | none => simpa using hx 0
      | some y => simpa using h n r xs y hx hop
    · intro h n r xs y hx hop
      simpa [hop] using h n r xs hx
  refine ⟨fun n r xs => (ops n r xs).getD (xs 0), ?_, ?_, key, ?_⟩
  · intro n r xs y
    exact realize_iff ops n r xs y
  · intro n r xs h
    obtain ⟨y, hy⟩ := (ex_iff ops n r xs).1 h
    apply (realize_iff ops n r xs _).2
    simp [hy]
  · intro A
    have : OMA.S_mo_450746.OpClosed ops = fun S =>
        ∀ n r xs, (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S := by
      funext S
      exact propext (key S)
    rw [this]
