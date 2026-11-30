import OMAStatements.S_mo_72124
import Mathlib

/-! Take the four by four torus. The first walk is a Hamiltonian cycle of the grid closing up in
the plane, the second is a snake through the rows ending at the lattice point (0,4). Any two
paths in the plane with the same endpoints are homotopic relative to the endpoints (the plane is
simply connected), and composing with the projection gives the two homotopies on the torus. The
meridian is not null-homotopic: projecting to the second circle factor and lifting through the
covering map from the reals, the lift of the meridian ends at 4 while the lift of the constant
path ends at 0, and lifts of homotopic paths have the same endpoint. -/

namespace OMA.P72124
open OMA.S_mo_72124

def wa : List Lattice := [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,2),(0,1),(0,0)]
def wb : List Lattice := [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,4)]

lemma ha : Hamiltonian 4 wa := by decide +kernel
lemma hb : Hamiltonian 4 wb := by decide +kernel
lemma ea : endpoint 0 wa = 0 := by decide +kernel
lemma eb : endpoint 0 wb = (0, 4) := by decide +kernel

instance : SimplyConnectedSpace Plane := inferInstance

lemma plane_htpy (f g : C(unitInterval, Plane)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f.HomotopicRel g {0, 1} := by
  let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  let Q : Path (f 0) (f 1) := ⟨g, h0.symm, h1.symm⟩
  exact SimplyConnectedSpace.paths_homotopic P Q



lemma real_a : (realize 4 wa).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  have h := (plane_htpy (trace 0 wa).toContinuousMap (ContinuousMap.const _ (point 0)) (by simp)
    (by
      have : (trace 0 wa) 1 = point (endpoint 0 wa) := (trace 0 wa).target
      show (trace 0 wa) 1 = point 0
      rw [this, ea])).comp_continuousMap (project 4)
  have e : (project 4).comp (ContinuousMap.const unitInterval (point 0)) =
      ContinuousMap.const unitInterval (0 : Torus 4) := by
    ext t <;> simp [project, point]
  rw [e] at h
  exact h

lemma real_b : (realize 4 wb).HomotopicRel (meridian 4) {0, 1} := by
  have h := (plane_htpy (trace 0 wb).toContinuousMap
    (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))).toContinuousMap
    (by
      show (trace 0 wb) 0 = (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))) 0
      rw [Path.source, Path.source]
      simp [point])
    (by
      have : (trace 0 wb) 1 = point (endpoint 0 wb) := (trace 0 wb).target
      show (trace 0 wb) 1 = (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))) 1
      rw [this, eb, Path.target]
      simp [point])).comp_continuousMap (project 4)
  exact h


lemma not_triv : ¬ (meridian 4).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  intro h
  have h' := h.comp_continuousMap (ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ)))
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle ((4 : ℕ) : ℝ)) := AddCircle.isCoveringMap_coe _
  have h0 : ((ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp (meridian 4)) 0 =
      (((0 : ℝ)) : AddCircle ((4 : ℕ) : ℝ)) := by
    simp [meridian, project]
  have h1 : ((ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp
      (ContinuousMap.const unitInterval (0 : Torus 4))) 0 =
      (((0 : ℝ)) : AddCircle ((4 : ℕ) : ℝ)) := by
    simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel h' 0 h0 h1
  have hconst : cov.liftPath ((ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp
      (ContinuousMap.const unitInterval (0 : Torus 4))) 0 h1 = ContinuousMap.const unitInterval 0 := by
    have := cov.liftPath_const (x := (((0 : ℝ)) : AddCircle ((4 : ℕ) : ℝ))) (e := 0) (by simp)
    convert this using 2
    · ext; simp
  let Γ : C(unitInterval, ℝ) := ⟨fun t => 4 * (t : ℝ), by fun_prop⟩
  have hΓ : Γ = cov.liftPath ((ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp
      (meridian 4)) 0 h0 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, by simp [Γ]⟩
    funext t
    simp [Γ, meridian, project, Path.segment]
    rw [AffineMap.lineMap_apply]
    simp [mul_comm]
  rw [← hΓ, hconst] at key
  simp [Γ] at key

end OMA.P72124

theorem OMA.solution : type_of% @OMA.S_mo_72124.main := by
  exact ⟨4, by norm_num, OMA.P72124.wa, OMA.P72124.wb, OMA.P72124.ha, OMA.P72124.hb,
    OMA.P72124.real_a, OMA.P72124.real_b, OMA.P72124.not_triv⟩
