import OMAStatements.S_mo_60836
import Mathlib

open OMA.S_mo_60836
open scoped commutatorElement

private theorem collect_cube {G : Type*} [Group G] {x y c : G}
    (hx : Commute c x) (hy : Commute c y) (hs : y * x = c * x * y) :
    (x * y) ^ 3 = x ^ 3 * y ^ 3 * c ^ 3 := by
  calc
    (x * y) ^ 3 = x * (y * x) * (y * x) * y := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x * (c * x * y) * (c * x * y) * y := by rw [hs]
    _ = (x * c) * x * ((y * c) * x) * y ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (x * c) * (x * c) * (y * x) * y ^ 2 := by rw [← hy.eq]; group
    _ = (c * x) * (c * x) * (c * x * y) * y ^ 2 := by rw [← hx.eq, hs]
    _ = (c * x) ^ 3 * y ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x ^ 3 * y ^ 3 * c ^ 3 := by
      rw [hx.mul_pow, mul_assoc, ((hx.pow_pow 3 3).mul_right (hy.pow_pow 3 3)).eq]

private theorem inverse_commutator_word {G : Type*} [Group G] {x y c : G}
    (hx : Commute c x) (hy : Commute c y) (hs : y * x = c * x * y) :
    y⁻¹ * x⁻¹ * y * x = c := by
  calc
    y⁻¹ * x⁻¹ * y * x = (y⁻¹ * x⁻¹) * (y * x) := by group
    _ = (y⁻¹ * x⁻¹) * c * x * y := by rw [hs]; group
    _ = c := by rw [← (hy.inv_right.mul_right hx.inv_right).eq]; group

theorem OMA.solution : type_of% @OMA.S_mo_60836.main := by
  let N := (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2
  let q := QuotientGroup.mk' N
  let x := q a
  let y := q b
  let c := q ⁅b, a⁆
  have hc : c = y * x * y⁻¹ * x⁻¹ := by
    simp only [c, x, y, commutatorElement_def, map_mul, map_inv]
  -- Every commutator becomes central modulo the third lower central subgroup.
  have central (g : FreeGroup (Fin 2)) : Commute c (q g) := by
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅q ⁅b, a⁆, q g⁆ = 1
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    change ⁅⁅b, a⁆, g⁆ ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1, ⊤⁆
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
      (Subgroup.mem_top g)
  have hs : y * x = c * x * y := by
    rw [hc]
    group
  have cube := collect_cube (central a) (central b) hs
  have hall := inverse_commutator_word (central a) (central b) hs
  have lift_eq (u v : FreeGroup (Fin 2)) (h : q u = q v) : ∃ g ∈ N, u = v * g :=
    ⟨v⁻¹ * u, QuotientGroup.eq.mp h.symm, (mul_inv_cancel_left v u).symm⟩
  constructor
  · apply lift_eq
    simp only [map_mul, map_inv, map_pow]
    change (x * y) ^ 3 = x ^ 3 * y ^ 3 * (y⁻¹ * x⁻¹ * y * x) ^ 3
    rw [hall]
    exact cube
  · apply lift_eq
    simp only [map_mul, map_inv, map_pow]
    change (x * y) ^ 3 = x ^ 3 * y ^ 3 * (y * x * y⁻¹ * x⁻¹) ^ 3
    rw [← hc]
    exact cube
