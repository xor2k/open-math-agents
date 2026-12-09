import Mathlib

/-- A "layered" (leveled) circuit: wires `E u v` only go from layer `i` to layer `i+1`.
Such a wiring is automatically acyclic. -/
theorem main {V : Type*} (E : V → V → Prop) (level : V → ℕ)
    (h : ∀ u v, E u v → level v = level u + 1) :
    ∀ v, ¬ Relation.TransGen E v v := by sorry