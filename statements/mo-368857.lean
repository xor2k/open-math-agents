import Mathlib

theorem main {G : Type*} [Group G] (a b : G) :
    (∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.lift (![a, b] : Fin 2 → G) w ≠ 1) ↔
      Function.Injective (FreeGroup.lift (![a, b] : Fin 2 → G)) := by sorry