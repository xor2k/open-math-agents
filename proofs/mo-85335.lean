import OMAStatements.S_mo_85335

open OMA.S_mo_85335

namespace OMA.P85335

section genus0

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem rigid (b : Module.Basis (Fin 2) K V) (f : V →ₗ[K] V) (u : V)
    (hf : FixesFramed K (⇑f) (b 0) (b 1)) (hu : ∀ a : K, u ≠ a • b 0)
    (hfix : ∃ μ : K, f u = μ • u) : ∃ c : K, ∀ x : V, f x = c • x := by
  obtain ⟨c, t, hc, h0, h1⟩ := hf
  obtain ⟨μ, hμ⟩ := hfix
  have key : ∀ x : V, f x = c • x + (b.repr x 1 * t) • b 0 := by
    intro x
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
      have h := b.sum_repr x
      rw [Fin.sum_univ_two] at h
      exact h.symm
    generalize b.repr x 0 = α at hx
    generalize b.repr x 1 = β at hx ⊢
    subst hx
    rw [map_add, map_smul, map_smul, h0, h1]
    module
  have hu' : b.repr u 1 ≠ 0 := by
    intro h
    apply hu (b.repr u 0)
    have h' := b.sum_repr u
    rw [Fin.sum_univ_two, h, zero_smul, add_zero] at h'
    exact h'.symm
  have e := key u
  rw [hμ] at e
  have e1 : μ * b.repr u 1 = c * b.repr u 1 := by
    have h := congrArg (fun y => b.repr y 1) e
    simpa [Module.Basis.repr_self, Finsupp.single_apply] using h
  have e0 : μ * b.repr u 0 = c * b.repr u 0 + b.repr u 1 * t := by
    have h := congrArg (fun y => b.repr y 0) e
    simpa [Module.Basis.repr_self, Finsupp.single_apply] using h
  have hμc : μ = c := mul_right_cancel₀ hu' e1
  have ht : t = 0 := by
    rw [hμc] at e0
    have h : b.repr u 1 * t = 0 := by linear_combination -e0
    exact (mul_eq_zero.1 h).resolve_left hu'
  refine ⟨c, fun x => ?_⟩
  rw [key x, ht, mul_zero, zero_smul, add_zero]

/-- The shear x -> x + t (second coordinate of x) b 0. -/
noncomputable def shear (b : Module.Basis (Fin 2) K V) (t : K) : V →ₗ[K] V :=
  LinearMap.id + (b.coord 1).smulRight (t • b 0)

theorem shear_apply (b : Module.Basis (Fin 2) K V) (t : K) (x : V) :
    shear b t x = x + b.repr x 1 • t • b 0 := by
  first
    | rfl
    | simp [shear, LinearMap.smulRight_apply, Module.Basis.coord_apply]

theorem repr_shear (b : Module.Basis (Fin 2) K V) (t : K) (x : V) :
    b.repr (shear b t x) 1 = b.repr x 1 := by
  rw [shear_apply]
  simp [Module.Basis.repr_self]

theorem shear_shear (b : Module.Basis (Fin 2) K V) (s t : K) (x : V) :
    shear b s (shear b t x) = shear b (s + t) x := by
  rw [shear_apply, repr_shear, shear_apply, shear_apply]
  module

theorem shear_zero (b : Module.Basis (Fin 2) K V) (x : V) : shear b 0 x = x := by
  rw [shear_apply, zero_smul, smul_zero, add_zero]

theorem nontrivial (b : Module.Basis (Fin 2) K V) :
    ∃ f : V →ₗ[K] V, Function.Bijective f ∧ FixesFramed K (⇑f) (b 0) (b 1) ∧
      ¬ ∃ c : K, ∀ x : V, f x = c • x := by
  refine ⟨shear b 1, ?_, ⟨1, 1, one_ne_zero, ?_, ?_⟩, ?_⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨shear b (-1), fun x => ?_, fun x => ?_⟩
    · rw [shear_shear, neg_add_cancel, shear_zero]
    · rw [shear_shear, add_neg_cancel, shear_zero]
  · rw [shear_apply]
    simp [Module.Basis.repr_self]
  · rw [shear_apply]
    simp [Module.Basis.repr_self]
  · rintro ⟨c, hc⟩
    have h : b.repr (shear b 1 (b 1)) 0 = b.repr (c • b 1) 0 := by rw [hc]
    rw [shear_apply] at h
    simp [Module.Basis.repr_self] at h

end genus0

section genus1

variable {K : Type} [Field K]

theorem shift_add (p q : K × K × K) : shift K (p + q) = shift K p + shift K q := by
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show (p.1 + q.1) + (p.2.2 + q.2.2) = (p.1 + p.2.2) + (q.1 + q.2.2)
  ring

theorem shift_smul (c : K) (p : K × K × K) : shift K (c • p) = c • shift K p := by
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show c * p.1 + c * p.2.2 = c * (p.1 + p.2.2)
  ring

theorem shift_three (h3 : (3 : K) = 0) (p : K × K × K) : shift K (shift K (shift K p)) = p := by
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show p.1 + p.2.2 + p.2.2 + p.2.2 = p.1
  linear_combination p.2.2 * h3

theorem cubic_shift (h3 : (3 : K) = 0) (p : K × K × K) : cubic K (shift K p) = cubic K p := by
  show p.2.1 ^ 2 * p.2.2 - (p.1 + p.2.2) ^ 3 + (p.1 + p.2.2) * p.2.2 ^ 2 =
    p.2.1 ^ 2 * p.2.2 - p.1 ^ 3 + p.1 * p.2.2 ^ 2
  linear_combination (-(p.1 ^ 2 * p.2.2 + p.1 * p.2.2 ^ 2)) * h3

theorem smooth (h3 : (3 : K) = 0) (p : K × K × K) (hc : cubic K p = 0) (hg : grad K p = 0) :
    p = 0 := by
  have g1 : -3 * p.1 ^ 2 + p.2.2 ^ 2 = 0 := congrArg Prod.fst hg
  have g3 : p.2.1 ^ 2 + 2 * p.1 * p.2.2 = 0 := congrArg (fun q : K × K × K => q.2.2) hg
  have hc' : p.2.1 ^ 2 * p.2.2 - p.1 ^ 3 + p.1 * p.2.2 ^ 2 = 0 := hc
  have hZ : p.2.2 = 0 := by
    have h : p.2.2 * p.2.2 = 0 := by linear_combination g1 + p.1 ^ 2 * h3
    exact mul_self_eq_zero.1 h
  have hY : p.2.1 = 0 := by
    have h : p.2.1 * p.2.1 = 0 := by linear_combination g3 - 2 * p.1 * hZ
    exact mul_self_eq_zero.1 h
  have hX : p.1 = 0 := by
    have h : p.1 * p.1 * p.1 = 0 := by
      linear_combination -hc' + (p.2.1 ^ 2 + p.1 * p.2.2) * hZ
    rcases mul_eq_zero.1 h with h' | h'
    · exact mul_self_eq_zero.1 h'
    · exact h'
  exact Prod.ext hX (Prod.ext hY hZ)

theorem on_curve_O : cubic K (0, 1, 0) = 0 := by
  show (1 : K) ^ 2 * 0 - 0 ^ 3 + 0 * 0 ^ 2 = 0
  ring

theorem tangent_O : Tangent K (0, 1, 0) (1, 0, 0) := by
  show (-3 * (0 : K) ^ 2 + 0 ^ 2) * 1 + (2 * 1 * 0) * 0 + (1 ^ 2 + 2 * 0 * 0) * 0 = 0
  ring

theorem tangent_ne : ¬ ∃ c : K, ((1, 0, 0) : K × K × K) = c • ((0, 1, 0) : K × K × K) := by
  rintro ⟨c, hc⟩
  have h : (1 : K) = c * 0 := congrArg Prod.fst hc
  rw [mul_zero] at h
  exact one_ne_zero h

theorem fixes_O : FixesFramed K (shift K) (0, 1, 0) (1, 0, 0) := by
  refine ⟨1, 0, one_ne_zero, ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (0 : K) + 0 = 1 * 0
      ring
    · show (1 : K) = 1 * 1
      ring
    · show (0 : K) = 1 * 0
      ring
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 : K) + 0 = 1 * 1 + 0 * 0
      ring
    · show (0 : K) = 1 * 0 + 0 * 1
      ring
    · show (0 : K) = 1 * 0 + 0 * 0
      ring

theorem on_curve_P : cubic K (0, 0, 1) = 0 := by
  show (0 : K) ^ 2 * 1 - 0 ^ 3 + 0 * 1 ^ 2 = 0
  ring

theorem moves_P : ¬ ∃ c : K, shift K (0, 0, 1) = c • ((0, 0, 1) : K × K × K) := by
  rintro ⟨c, hc⟩
  have h : (0 : K) + 1 = c * 0 := congrArg Prod.fst hc
  rw [mul_zero, zero_add] at h
  exact one_ne_zero h

end genus1

end OMA.P85335

theorem OMA.solution : type_of% @OMA.S_mo_85335.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ b f u hf hu hfix
    exact OMA.P85335.rigid b f u hf hu hfix
  · intro K V _ _ _ b
    exact OMA.P85335.nontrivial b
  · intro K _ _
    have h3 : (3 : K) = 0 := by
      have h := CharP.cast_eq_zero K 3
      exact_mod_cast h
    exact ⟨OMA.P85335.shift_add, OMA.P85335.shift_smul, OMA.P85335.shift_three h3,
      OMA.P85335.cubic_shift h3, OMA.P85335.smooth h3, OMA.P85335.on_curve_O,
      OMA.P85335.tangent_O, OMA.P85335.tangent_ne, OMA.P85335.fixes_O, OMA.P85335.on_curve_P,
      OMA.P85335.moves_P⟩
