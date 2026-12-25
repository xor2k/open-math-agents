import OMAStatements.S_mo_268678
import Mathlib

open OMA.S_mo_268678

theorem OMA.solution : type_of% @OMA.S_mo_268678.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) ω⁻ is alternating, nondegenerate, and Δ is Lagrangian
    intro R V _ _ _ ω halt hnd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      change ω u.1 u.1 - ω u.2 u.2 = 0
      rw [halt u.1, halt u.2, sub_self]
    · intro u hu
      have h1 : ∀ y : V, ω u.1 y = 0 := fun y => by
        have := hu (y, 0)
        change ω u.1 y - ω u.2 0 = 0 at this
        simpa using this
      have h2 : ∀ y : V, ω u.2 y = 0 := fun y => by
        have := hu (0, y)
        change ω u.1 0 - ω u.2 y = 0 at this
        simpa using this
      exact Prod.ext (hnd u.1 h1) (hnd u.2 h2)
    · rintro u ⟨x, rfl⟩ w ⟨y, rfl⟩
      change ω x y - ω x y = 0
      exact sub_self _
    · intro u hu
      have hdiff : ∀ y : V, ω (u.1 - u.2) y = 0 := fun y => by
        have := hu (y, y) ⟨y, rfl⟩
        change ω u.1 y - ω u.2 y = 0 at this
        simpa [map_sub] using this
      have heq : u.1 = u.2 := sub_eq_zero.mp (hnd (u.1 - u.2) hdiff)
      exact ⟨u.1, Prod.ext rfl heq⟩
  · -- (2) finrank Δ = finrank V = (1/2) finrank (V × V)
    intro K V _ _ _ _
    have hinj : Function.Injective (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V) := by
      intro x y h
      exact congrArg Prod.fst h
    have hrk : Module.finrank K (diagSubmodule K V) = Module.finrank K V :=
      LinearMap.finrank_range_of_inj hinj
    rw [hrk, Module.finrank_prod]
    omega
  · -- (3) Graph of f is isotropic iff f preserves ω
    intro R V _ _ _ ω f
    constructor
    · intro h x y
      have := h (x, f x) ⟨x, rfl⟩ (y, f y) ⟨y, rfl⟩
      change ω x y - ω (f x) (f y) = 0 at this
      exact (sub_eq_zero.mp this).symm
    · rintro hf u ⟨x, rfl⟩ w ⟨y, rfl⟩
      change ω x y - ω (f x) (f y) = 0
      rw [hf x y, sub_self]
  · -- (4) Graph of a symplectomorphism is maximally isotropic
    intro R V _ _ _ ω hnd e he u hu
    have hdiff : ∀ y : V, ω (e u.1 - u.2) (e y) = 0 := fun y => by
      have := hu (y, e y) ⟨y, rfl⟩
      change ω u.1 y - ω u.2 (e y) = 0 at this
      have hsub : ω (e u.1 - u.2) (e y) = ω (e u.1) (e y) - ω u.2 (e y) := by
        simp [map_sub]
      rw [hsub, he u.1 y, this]
    have hall : ∀ z : V, ω (e u.1 - u.2) z = 0 := fun z => by
      have := hdiff (e.symm z)
      simpa using this
    have heq : e u.1 = u.2 := sub_eq_zero.mp (hnd (e u.1 - u.2) hall)
    exact ⟨u.1, Prod.ext rfl heq⟩
  · -- (5) Swap involution reverses ω⁻ and fixes Δ
    intro R V _ _ _ ω u w
    refine ⟨?_, ?_⟩
    · change ω u.2 w.2 - ω u.1 w.1 = -(ω u.1 w.1 - ω u.2 w.2)
      ring
    · rintro ⟨x, rfl⟩
      rfl
  · -- (6) Shifted-degree product and unit degree arithmetic
    intro d x y u
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      have := h 0
      omega
    · rintro rfl z
      omega
