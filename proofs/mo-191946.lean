import OMAStatements.S_mo_191946
import Mathlib

namespace OMA.P_mo_191946

open OMA.S_mo_191946

/-- the permutation (1, 3, 0, 2) in one-line notation -/
def w4 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

/-- the operator E_12 (zero-based): it sends e_2 to e_1 -/
def Y4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def sA : FreeSlot w4 := ⟨((0 : Fin 4), (0 : Fin 4)), by decide⟩
def sC : FreeSlot w4 := ⟨((2 : Fin 4), (1 : Fin 4)), by decide⟩

/-- the point with coordinates a at slot (0,0), c at slot (2,1), and 0 elsewhere -/
def pt (a c : ℂ) : FreeSlot w4 → ℂ := fun s =>
  if s.1 = ((0 : Fin 4), (0 : Fin 4)) then a else if s.1 = ((2 : Fin 4), (1 : Fin 4)) then c else 0

lemma Y4_upper : StrictlyUpper Y4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Y4]

lemma mem_necessary (x : FreeSlot w4 → ℂ) (hx : x ∈ springerIntersection Y4 w4) :
    x sA * x sC = 0 := by
  obtain ⟨U, hU, h⟩ := hx
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_four, echelonMatrix, Y4, w4] at h11 h01
  have z : ∀ k : Fin 4, (1 : Fin 4) ≤ k → U k 1 = 0 := fun k hk => hU k 1 hk
  have z1 := z 1 (by decide)
  have z2 := z 2 (by decide)
  have z3 := z 3 (by decide)
  simp only [z1, z2] at h11 h01
  have e1 : x sC = U 0 1 := h11
  have e2 : 0 = x sA * U 0 1 := by
    rw [mul_zero, add_zero, add_zero] at h01
    exact h01
  rw [e1]
  exact e2.symm

lemma pt_mem (a c : ℂ) (hac : a * c = 0) : pt a c ∈ springerIntersection Y4 w4 := by
  refine ⟨!![0, c, 0, 1; 0, 0, 0, 0; 0, 0, 0, -a; 0, 0, 0, 0], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, echelonMatrix, Y4, w4, pt] <;>
      exact mul_eq_zero.mp hac

lemma pt_A (a c : ℂ) : pt a c sA = a := by simp [pt, sA]
lemma pt_C (a c : ℂ) : pt a c sC = c := by simp [pt, sC]

end OMA.P_mo_191946

theorem OMA.solution : type_of% @OMA.S_mo_191946.main := by
  open OMA.P_mo_191946 in
  refine ⟨4, Y4, w4, Y4_upper, ⟨pt 0 0, pt_mem 0 0 (by ring)⟩, ?_⟩
  rintro ⟨d, f, g, h1, h2⟩
  have hprod : g sA * g sC = 0 := by
    apply MvPolynomial.funext
    intro y
    have := mem_necessary _ (h2 y).1
    simpa using this
  rcases mul_eq_zero.mp hprod with hA | hC
  · have := congrFun (h1 (pt 1 0) (pt_mem 1 0 (by ring))) sA
    simp only [hA, map_zero, pt_A] at this
    exact one_ne_zero this.symm
  · have := congrFun (h1 (pt 0 1) (pt_mem 0 1 (by ring))) sC
    simp only [hC, map_zero, pt_C] at this
    exact one_ne_zero this.symm
