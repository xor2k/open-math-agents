import OMAStatements.S_mo_352230
import Mathlib

open OMA.S_mo_352230
open Matrix Polynomial

namespace Mo352230

def offDiagonal (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then 0 else u

noncomputable def sampleOne : Fin 2 → ℝ := ![1, -1]

noncomputable def sampleTwo : Fin 8 → ℝ := ![2, -2, 0, 0, 0, 0, 0, 0]

lemma moments_of_average {s : ℕ} (f : Fin s → ℝ)
    (hmean : average f = 0) (hvar : average (fun a => (f a) ^ 2) = 1) :
    hasMoments (k := 0) (fun i : Fin 2 => i) (fun _ => 1)
      (fun a => offDiagonal (f a)) := by
  constructor
  · intro a
    constructor
    · ext i j
      simp [offDiagonal, eq_comm]
    · intro i j hij hji
      change i.val + 1 ≠ j.val at hij
      change j.val + 1 ≠ i.val at hji
      have h : i = j := Fin.ext (by omega)
      simp [offDiagonal, h]
  · intro i j hij
    have h : i ≠ j := by
      intro he
      subst j
      omega
    simpa [offDiagonal, h] using And.intro hmean hvar

lemma charpoly_offDiagonal (u : ℝ) :
    (offDiagonal u).charpoly = X * X - C (-u) * C (-u) := by
  simp [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix, Matrix.sub_apply,
    Matrix.map_apply, offDiagonal]

lemma multiplicity_offDiagonal_ne (u : ℝ) (hu : u ≠ 0) :
    (offDiagonal u).charpoly.rootMultiplicity 0 = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  have hr := (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (offDiagonal u)).ne_zero).mp hp
  rw [charpoly_offDiagonal] at hr
  exact hu (by simpa [Polynomial.IsRoot, mul_eq_zero] using hr)

lemma multiplicity_offDiagonal_zero :
    0 < (offDiagonal (0 : ℝ)).charpoly.rootMultiplicity 0 := by
  apply Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (offDiagonal 0)).ne_zero |>.mpr
  rw [charpoly_offDiagonal]
  simp [Polynomial.IsRoot]

end Mo352230

open Mo352230

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352230.main) := by
  intro h
  have hm := moments_of_average sampleOne
    (by norm_num [average, Fin.sum_univ_succ, sampleOne])
    (by norm_num [average, Fin.sum_univ_succ, sampleOne])
  have hn := moments_of_average sampleTwo
    (by norm_num [average, Fin.sum_univ_succ, sampleTwo])
    (by norm_num [average, Fin.sum_univ_succ, sampleTwo])
  have he := h 0 2 2 8 (by decide) (by decide) (fun i => i) Function.surjective_id
    (fun _ => 1) (fun a => offDiagonal (sampleOne a)) (fun a => offDiagonal (sampleTwo a)) hm hn 0
  have hm0 : spectralMass (fun a => offDiagonal (sampleOne a)) 0 = 0 := by
    norm_num [spectralMass, average, Fin.sum_univ_succ, sampleOne, multiplicity_offDiagonal_ne]
  have hn0 : 0 < spectralMass (fun a => offDiagonal (sampleTwo a)) 0 := by
    unfold spectralMass average
    apply div_pos _ (by norm_num)
    apply Finset.sum_pos'
    · intro a _
      positivity
    · refine ⟨2, Finset.mem_univ _, ?_⟩
      change 0 < ((offDiagonal (0 : ℝ)).charpoly.rootMultiplicity 0 : ℝ) / (2 : ℝ)
      exact div_pos (by exact_mod_cast multiplicity_offDiagonal_zero) (by norm_num)
  rw [hm0] at he
  exact (ne_of_gt hn0) he.symm
