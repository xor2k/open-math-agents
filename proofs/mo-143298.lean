import OMAStatements.S_mo_143298
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace OMA.S_mo_143298

variable {A B C : Type*}

private theorem flattenAB_injective : Function.Injective (@flattenAB A B C) := by
  intro u v h
  funext a b c
  exact congrArg (fun M => M (a, b) c) h

private theorem flattenAC_injective : Function.Injective (@flattenAC A B C) := by
  intro u v h
  funext a b c
  exact congrArg (fun M => M (a, c) b) h

/- The local projectors of Riedel (arXiv:1310.4473, § I) are extended by
   the identity on the other factors. In a pair flattening that retains
   the site, the extension acts by left matrix multiplication. -/
private theorem flattenAB_actA [Fintype A] [Fintype B] [DecidableEq B]
    (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAB (actA P u) = (P ⊗ₖ (1 : Matrix B B ℂ)) * flattenAB u := by
  ext ⟨a, b⟩ c : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, flattenAB, actA,
    mul_ite, ite_mul]

private theorem flattenAB_actB [Fintype A] [Fintype B] [DecidableEq A]
    (Q : Matrix B B ℂ) (u : Tensor A B C) :
    flattenAB (actB Q u) = ((1 : Matrix A A ℂ) ⊗ₖ Q) * flattenAB u := by
  ext ⟨a, b⟩ c : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply, flattenAB, actB, ite_mul]

private theorem flattenAC_actA [Fintype A] [Fintype C] [DecidableEq C]
    (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAC (actA P u) = (P ⊗ₖ (1 : Matrix C C ℂ)) * flattenAC u :=
  flattenAB_actA P (fun a c b => u a b c)

private theorem flattenAC_actC [Fintype A] [Fintype C] [DecidableEq A]
    (R : Matrix C C ℂ) (u : Tensor A B C) :
    flattenAC (actC R u) = ((1 : Matrix A A ℂ) ⊗ₖ R) * flattenAC u :=
  flattenAB_actB R (fun a c b => u a b c)

private theorem mul_eq_mul_iff_gram {D E : Type*} [Fintype D] [Fintype E]
    (L M : Matrix D D ℂ) (X : Matrix D E ℂ) :
    L * X = M * X ↔ L * (X * Xᴴ) = M * (X * Xᴴ) := by
  calc
    L * X = M * X ↔ (L - M) * X = 0 := by rw [Matrix.sub_mul, sub_eq_zero]
    _ ↔ (L - M) * (X * Xᴴ) = 0 := (Matrix.mul_self_mul_conjTranspose_eq_zero X _).symm
    _ ↔ _ := by rw [Matrix.sub_mul, sub_eq_zero]

private theorem actA_eq_actB_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] (u : Tensor A B C) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    actA P u = actB Q u ↔
      (P ⊗ₖ (1 : Matrix B B ℂ)) * reducedAB u = ((1 : Matrix A A ℂ) ⊗ₖ Q) * reducedAB u := by
  rw [← flattenAB_injective.eq_iff, flattenAB_actA, flattenAB_actB, reducedAB, mul_eq_mul_iff_gram]

private theorem actA_eq_actC_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq C] (u : Tensor A B C) (P : Matrix A A ℂ) (R : Matrix C C ℂ) :
    actA P u = actC R u ↔
      (P ⊗ₖ (1 : Matrix C C ℂ)) * reducedAC u = ((1 : Matrix A A ℂ) ⊗ₖ R) * reducedAC u := by
  rw [← flattenAC_injective.eq_iff, flattenAC_actA, flattenAC_actC, reducedAC, mul_eq_mul_iff_gram]

private theorem reducedAB_actA [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    (P : Matrix A A ℂ) (u : Tensor A B C) :
    reducedAB (actA P u) = (P ⊗ₖ (1 : Matrix B B ℂ)) * reducedAB u * (P ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  simp only [reducedAB, flattenAB_actA, conjTranspose_mul, Matrix.mul_assoc]

private theorem reducedAC_actA [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (P : Matrix A A ℂ) (u : Tensor A B C) :
    reducedAC (actA P u) = (P ⊗ₖ (1 : Matrix C C ℂ)) * reducedAC u * (P ⊗ₖ (1 : Matrix C C ℂ))ᴴ :=
  reducedAB_actA P (fun a c b => u a b c)

private theorem reducedAB_eq_zero_iff [Fintype C] (u : Tensor A B C) :
    reducedAB u = 0 ↔ u = 0 := by
  rw [reducedAB, Matrix.self_mul_conjTranspose_eq_zero]
  change flattenAB u = flattenAB 0 ↔ u = 0
  exact flattenAB_injective.eq_iff

end OMA.S_mo_143298

open OMA.S_mo_143298

theorem OMA.solution : type_of% @OMA.S_mo_143298.main := by
  constructor
  · intro A B C _ _ _ _ _ _ u v hAB hAC
    have hAgree (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) :
        Agrees u P Q R ↔ Agrees v P Q R := by
      simp only [Agrees, actA_eq_actB_iff, actA_eq_actC_iff, hAB, hAC]
    have hBranchAB (P : Matrix A A ℂ) :
        reducedAB (actA P u) = reducedAB (actA P v) := by
      rw [reducedAB_actA, reducedAB_actA, hAB]
    have hBranchAC (P : Matrix A A ℂ) :
        reducedAC (actA P u) = reducedAC (actA P v) := by
      rw [reducedAC_actA, reducedAC_actA, hAC]
    have hBranchZero (P : Matrix A A ℂ) : actA P u = 0 ↔ actA P v = 0 := by
      rw [← reducedAB_eq_zero_iff (actA P u), hBranchAB, reducedAB_eq_zero_iff]
    refine ⟨hAgree, fun P => ⟨hBranchAB P, hBranchAC P, ?_⟩, ?_⟩
    · exact congrArg (fun M => M.trace.re) (hBranchAB P)
    · intro K _ P Q R
      simp only [LocalRecords, ne_eq, hAgree, hBranchZero]
  · intro A B C _ _ _ _ _ _ _ u hUnit P Q hAgree hIdem
    have hLift := hUnit.mul_right_cancel ((actA_eq_actB_iff u P Q).mp hAgree)
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    let z := Q b b
    have hP : P = Matrix.scalar A z := by
      ext i j : 1
      have hij := congrArg (fun M => M (i, b) (j, b)) hLift
      simpa [Matrix.one_apply, Matrix.diagonal_apply, ite_mul, z] using hij
    have hQ : Q = Matrix.scalar B z := by
      have haa : P a a = z := by rw [hP, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      ext i j : 1
      have hij := congrArg (fun M => M (a, i) (a, j)) hLift
      simpa [Matrix.one_apply, Matrix.diagonal_apply, mul_ite, haa] using hij.symm
    have hzz : z * z = z := by
      apply (Matrix.scalar_inj (n := A)).mp
      rw [map_mul, ← hP, hIdem]
    have hz : z * (z - 1) = 0 := by rw [mul_sub, mul_one, hzz, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl ⟨by rw [hP, h, map_zero], by rw [hQ, h, map_zero]⟩
    · have h' := sub_eq_zero.mp h
      exact Or.inr ⟨by rw [hP, h', map_one], by rw [hQ, h', map_one]⟩
