import OMAStatements.S_mo_222671
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_222671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  let _ : LieRing ℂ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  let _ : LieAlgebra.IsSemisimple ℂ ℂ := h ℂ ℂ (by
    intro b hb _
    refine ⟨0, ?_⟩
    intro x y
    rw [LinearMap.zero_apply]
    calc
      b x y = b (x • 1) (y • 1) := by simp
      _ = 0 := by
        rw [b.map_smul]
        change x • b 1 (y • 1) = 0
        rw [map_smul, hb, smul_zero, smul_zero])
  let _ : IsLieAbelian ℂ := ⟨by
    intro x y
    change x * y - y * x = 0
    rw [mul_comm x y, sub_self]⟩
  have hbot : LieAlgebra.radical ℂ ℂ = ⊥ :=
    LieAlgebra.radical_eq_bot
  have htop : LieAlgebra.radical ℂ ℂ = ⊤ :=
    LieAlgebra.radical_eq_top_of_isSolvable ℂ ℂ
  have hmem : (1 : ℂ) ∈ (⊤ : LieIdeal ℂ ℂ) := by simp
  rw [← htop, hbot] at hmem
  simp at hmem
