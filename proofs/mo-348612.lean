import OMAStatements.S_mo_348612
import Mathlib

namespace H348612
open OMA.S_mo_348612 MonoidAlgebra
lemma p1 : σ * Equiv.swap 0 1 = Equiv.swap 1 2 * σ := by decide
lemma p2 : σ * Equiv.swap 1 2 = Equiv.swap 2 0 * σ := by decide
lemma p3 : σ * Equiv.swap 2 0 = Equiv.swap 0 1 * σ := by decide
lemma all6 (g : Equiv.Perm (Fin 3)) : g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = Equiv.swap 0 1 ∨
    g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by revert g; decide

lemma ne1 : ¬ ((1 : Equiv.Perm (Fin 3)) = σ) := by decide
lemma ne2 : ¬ ((1 : Equiv.Perm (Fin 3)) = σ * σ) := by decide
lemma ne3 : ¬ ((1 : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1) := by decide
lemma ne4 : ¬ ((1 : Equiv.Perm (Fin 3)) = Equiv.swap (1 : Fin 3) 2) := by decide
lemma ne5 : ¬ ((1 : Equiv.Perm (Fin 3)) = Equiv.swap (2 : Fin 3) 0) := by decide
lemma ne6 : ¬ (σ = (1 : Equiv.Perm (Fin 3))) := by decide
lemma ne7 : ¬ (σ = σ * σ) := by decide
lemma ne8 : ¬ (σ = Equiv.swap (0 : Fin 3) 1) := by decide
lemma ne9 : ¬ (σ = Equiv.swap (1 : Fin 3) 2) := by decide
lemma ne10 : ¬ (σ = Equiv.swap (2 : Fin 3) 0) := by decide
lemma ne11 : ¬ (σ * σ = (1 : Equiv.Perm (Fin 3))) := by decide
lemma ne12 : ¬ (σ * σ = σ) := by decide
lemma ne13 : ¬ (σ * σ = Equiv.swap (0 : Fin 3) 1) := by decide
lemma ne14 : ¬ (σ * σ = Equiv.swap (1 : Fin 3) 2) := by decide
lemma ne15 : ¬ (σ * σ = Equiv.swap (2 : Fin 3) 0) := by decide
lemma ne16 : ¬ (Equiv.swap (0 : Fin 3) 1 = (1 : Equiv.Perm (Fin 3))) := by decide
lemma ne17 : ¬ (Equiv.swap (0 : Fin 3) 1 = σ) := by decide
lemma ne18 : ¬ (Equiv.swap (0 : Fin 3) 1 = σ * σ) := by decide
lemma ne19 : ¬ (Equiv.swap (0 : Fin 3) 1 = Equiv.swap (1 : Fin 3) 2) := by decide
lemma ne20 : ¬ (Equiv.swap (0 : Fin 3) 1 = Equiv.swap (2 : Fin 3) 0) := by decide
lemma ne21 : ¬ (Equiv.swap (1 : Fin 3) 2 = (1 : Equiv.Perm (Fin 3))) := by decide
lemma ne22 : ¬ (Equiv.swap (1 : Fin 3) 2 = σ) := by decide
lemma ne23 : ¬ (Equiv.swap (1 : Fin 3) 2 = σ * σ) := by decide
lemma ne24 : ¬ (Equiv.swap (1 : Fin 3) 2 = Equiv.swap (0 : Fin 3) 1) := by decide
lemma ne25 : ¬ (Equiv.swap (1 : Fin 3) 2 = Equiv.swap (2 : Fin 3) 0) := by decide
lemma ne26 : ¬ (Equiv.swap (2 : Fin 3) 0 = (1 : Equiv.Perm (Fin 3))) := by decide
lemma ne27 : ¬ (Equiv.swap (2 : Fin 3) 0 = σ) := by decide
lemma ne28 : ¬ (Equiv.swap (2 : Fin 3) 0 = σ * σ) := by decide
lemma ne29 : ¬ (Equiv.swap (2 : Fin 3) 0 = Equiv.swap (0 : Fin 3) 1) := by decide
lemma ne30 : ¬ (Equiv.swap (2 : Fin 3) 0 = Equiv.swap (1 : Fin 3) 2) := by decide

lemma ext' {x y : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  coeff_inj.mp (Finsupp.ext h)

lemma comm_iff (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    e σ * f = f * e σ ↔ ∀ g, f.coeff (σ⁻¹ * g) = f.coeff (g * σ⁻¹) := by
  constructor
  · intro h g
    have := congrArg (fun x => x.coeff g) h
    simpa [coeff_single_mul_apply, coeff_mul_single_apply] using this
  · intro h
    apply ext'
    intro g
    simp [coeff_single_mul_apply, coeff_mul_single_apply, h g]

lemma gen_comm : ∀ x ∈ ({e 1, e σ, e (σ * σ), t} : Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
    e σ * x = x * e σ := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simp
  · rfl
  · simp only [e, single_mul_single, mul_one]; rw [mul_assoc]
  · simp only [t, e, mul_add, add_mul, single_mul_single, mul_one, p1, p2, p3]; abel

theorem part1 (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    e σ * f = f * e σ ↔ f ∈ Submodule.span ℂ {e 1, e σ, e (σ * σ), t} := by
  constructor
  · intro h
    rw [comm_iff] at h
    have h1 := h (σ * Equiv.swap 0 1)
    have h2 := h (σ * Equiv.swap 1 2)
    rw [show σ⁻¹ * (σ * Equiv.swap 0 1) = Equiv.swap 0 1 by decide,
      show σ * Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 1 2 by decide] at h1
    rw [show σ⁻¹ * (σ * Equiv.swap 1 2) = Equiv.swap 1 2 by decide,
      show σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 by decide] at h2
    have hf : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ)
        + f.coeff (Equiv.swap 0 1) • t := by
      apply ext'
      intro g
      rcases all6 g with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [t, e, Finsupp.single_apply, ne1, ne2, ne3, ne4, ne5, ne6, ne7, ne8, ne9, ne10, ne11, ne12, ne13, ne14, ne15, ne16, ne17, ne18, ne19, ne20, ne21, ne22, ne23, ne24, ne25, ne26, ne27, ne28, ne29, ne30, h1, h2]
    rw [hf]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact gen_comm x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]

theorem part2 : LinearIndependent ℂ ![e 1, e σ, e (σ * σ), t] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcg : ∀ g, (∑ i, c i • ![e 1, e σ, e (σ * σ), t] i).coeff g = 0 := by
    intro g; rw [hc]; rfl
  have a1 := hcg 1
  have a2 := hcg σ
  have a3 := hcg (σ * σ)
  have a4 := hcg (Equiv.swap 0 1)
  simp [Fin.sum_univ_four, t, e, Finsupp.single_apply, ne1, ne2, ne3, ne4, ne5, ne6, ne7, ne8, ne9, ne10, ne11, ne12, ne13, ne14, ne15, ne16, ne17, ne18, ne19, ne20, ne21, ne22, ne23, ne24, ne25, ne26, ne27, ne28, ne29, ne30] at a1 a2 a3 a4
  intro i
  fin_cases i <;> simp_all
end H348612

open H348612 in
theorem OMA.solution : type_of% @OMA.S_mo_348612.main := ⟨part1, part2⟩
