import OMAStatements.S_mo_486492
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_486492.EnergyProof

open scoped BigOperators Matrix

private lemma quat_ext {R : Type*} {x y : Quat R}
    (h₀ : x.re = y.re) (h₁ : x.imI = y.imI)
    (h₂ : x.imJ = y.imJ) (h₃ : x.imK = y.imK) : x = y := by
  cases x
  cases y
  simp_all

private lemma sum_skew {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (A : Fin k → Fin k → R),
      (∀ a, A a a = 0) → (∀ a b, A a b + A b a = 0) →
      ∑ a, ∑ b, A a b = 0
  | 0, _, _, _ => by simp
  | k + 1, A, hd, hs => by
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    have hcross : (∑ a : Fin k, A a.succ 0) + (∑ a : Fin k, A 0 a.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun a _ => hs a.succ 0
    have htail : (∑ a : Fin k, ∑ b : Fin k, A a.succ b.succ) = 0 :=
      sum_skew k (fun a b => A a.succ b.succ) (fun a => hd a.succ)
        (fun a b => hs a.succ b.succ)
    rw [hd, zero_add, ← add_assoc, hcross, htail, add_zero]

private lemma pure_real_part {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (e : Quat R)
    (hf : ∀ a b, f a b = f b a) (he : e.re = 0) :
    (adhmCurvComp k f U e).re = 0 := by
  dsimp [adhmCurvComp, qSum, qScale]
  apply sum_skew
  · intro a
    simp only [qMul, qConj, he]
    ring
  · intro a b
    rw [hf b a]
    simp only [qMul, qConj, he]
    ring

private def coord {R : Type*} (x : Quat R) : Fin 4 → R :=
  ![x.re, x.imI, x.imJ, x.imK]

private lemma sum_four {R : Type*} [AddCommMonoid R] (g : Fin 4 → R) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g 0 + (g 1 + (g 2 + g 3)) = _
  ac_rfl

private def coords {R : Type*} {k : ℕ} (U : Fin k → Quat R) :
    Matrix (Fin k) (Fin 4) R :=
  Matrix.of fun a => coord (U a)

private def tensor {R : Type*} [CommRing R] {k : ℕ}
    (f : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R) :
    Matrix (Fin 4) (Fin 4) R :=
  (coords U)ᵀ * f * coords U

private lemma tensor_apply {R : Type*} [CommRing R] {k : ℕ}
    (f : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R) (i j : Fin 4) :
    tensor f U i j = ∑ a, ∑ b, f a b * (coord (U a) i * coord (U b) j) := by
  simp only [tensor, Matrix.mul_apply, Matrix.transpose_apply, coords, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma basis_curvature {R : Type*} [CommRing R] {k : ℕ}
    (f : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R) :
    let S := tensor f U
    adhmCurvComp k f U qI =
      ⟨S 1 0 - S 0 1 + S 3 2 - S 2 3,
       S 1 1 + S 0 0 - S 3 3 - S 2 2,
       S 1 2 - S 0 3 - S 3 0 + S 2 1,
       S 1 3 + S 0 2 + S 3 1 + S 2 0⟩ ∧
    adhmCurvComp k f U qJ =
      ⟨S 2 0 - S 3 1 - S 0 2 + S 1 3,
       S 2 1 + S 3 0 + S 0 3 + S 1 2,
       S 2 2 - S 3 3 + S 0 0 - S 1 1,
       S 2 3 + S 3 2 - S 0 1 - S 1 0⟩ ∧
    adhmCurvComp k f U qK =
      ⟨S 3 0 + S 2 1 - S 1 2 - S 0 3,
       S 3 1 - S 2 0 + S 1 3 - S 0 2,
       S 3 2 + S 2 3 + S 1 0 + S 0 1,
       S 3 3 - S 2 2 - S 1 1 + S 0 0⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply quat_ext <;>
    simp only [adhmCurvComp, qSum, qScale, tensor_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;>
    simp [qMul, qConj, qI, qJ, qK, coord] <;> ring

private lemma tensor_energy {R : Type*} [CommRing R] {k : ℕ}
    (f : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R)
    (hf : ∀ a b, f a b = f b a) :
    adhmEnergyCore k f U =
      4 * Matrix.trace (tensor f U * tensor f U) - Matrix.trace (tensor f U) ^ 2 := by
  have hft : fᵀ = f := Matrix.ext fun a b => hf b a
  have ht : (tensor f U)ᵀ = tensor f U := by
    simp only [tensor, Matrix.transpose_mul, Matrix.transpose_transpose, hft, Matrix.mul_assoc]
  have hs (i j : Fin 4) : tensor f U i j = tensor f U j i :=
    congrArg (fun M => M j i) ht
  obtain ⟨hi, hj, hk⟩ := basis_curvature f U
  simp only [adhmEnergyCore, hi, hj, hk, qNormSq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, sum_four]
  simp only [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  ring

private lemma gram_eq {R : Type*} [CommRing R] {k : ℕ} (U : Fin k → Quat R) :
    (gramMatrix k U : Matrix (Fin k) (Fin k) R) = coords U * (coords U)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_four, coords, Matrix.of_apply]
  change _ = (U a).re * (U b).re + (U a).imI * (U b).imI +
    (U a).imJ * (U b).imJ + (U a).imK * (U b).imK
  dsimp [gramMatrix, qMul, qConj]
  ring

private lemma trace_formula {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (hf : ∀ a b, f a b = f b a) :
    adhmEnergyCore k f U =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
      (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  let X := coords U
  let F : Matrix (Fin k) (Fin k) R := f
  let B := F * X
  let G : Matrix (Fin k) (Fin k) R := gramMatrix k U
  change adhmEnergyCore k f U = 4 * Matrix.trace ((F * G) * (F * G)) -
    Matrix.trace (F * G) ^ 2
  have hFG : F * G = B * Xᵀ := by
    have hG : G = X * Xᵀ := gram_eq U
    rw [hG, Matrix.mul_assoc]
  have hS : tensor f U = Xᵀ * B := Matrix.mul_assoc Xᵀ F X
  rw [tensor_energy f U hf, hS, hFG, Matrix.trace_mul_comm Xᵀ B]
  congr 2
  calc
    Matrix.trace ((Xᵀ * B) * (Xᵀ * B)) = Matrix.trace (Xᵀ * (B * (Xᵀ * B))) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.trace ((B * (Xᵀ * B)) * Xᵀ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((B * Xᵀ) * (B * Xᵀ)) := by simp only [Matrix.mul_assoc]

private lemma gauge_invariance {R : Type*} [CommRing R] (k : ℕ)
    (f O : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R)
    (hO : ∀ a b, matMul k (matTransp k O) O a b = if a = b then 1 else 0) :
    adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
      adhmEnergyCore k f U := by
  have hOrth : Oᵀ * O = 1 := by
    ext a b
    rw [Matrix.one_apply]
    exact hO a b
  have hX : coords (quatVecAct k O U) = O * coords U := by
    ext a i
    fin_cases i <;> rfl
  let f' : Matrix (Fin k) (Fin k) R := O * f * Oᵀ
  let U' := quatVecAct k O U
  have hS : tensor f' U' = tensor f U := by
    let X := coords U
    change (coords (quatVecAct k O U))ᵀ * (O * f * Oᵀ) * coords (quatVecAct k O U) =
      Xᵀ * f * X
    rw [hX, Matrix.transpose_mul]
    change (Xᵀ * Oᵀ) * (O * f * Oᵀ) * (O * X) = Xᵀ * f * X
    calc
      _ = Xᵀ * ((Oᵀ * O) * (f * ((Oᵀ * O) * X))) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hOrth, Matrix.mul_assoc]
  obtain ⟨hi, hj, hk⟩ := basis_curvature f' U'
  obtain ⟨hi', hj', hk'⟩ := basis_curvature f U
  change adhmEnergyCore k f' U' = adhmEnergyCore k f U
  simp only [adhmEnergyCore, hi, hj, hk, hi', hj', hk', hS]

private lemma bpst (K : Type) [Field K] (b q : Quat K) (lam : K) :
    let rSq := qNormSq (qAdd q (qScale (-1) b))
    rSq ≠ 0 → lam * lam + rSq ≠ 0 →
    let u : Quat K := qScale (lam * rSq⁻¹) (qAdd b (qScale (-1) q))
    let U : Fin 1 → Quat K := fun _ => u
    let f : Fin 1 → Fin 1 → K := fun _ _ => (lam * lam + rSq)⁻¹
    let sigSq : K := (1 + qNormSq u)⁻¹
    sigSq * sigSq * adhmEnergyCore 1 f U = 3 * lam ^ 4 / (lam * lam + rSq) ^ 4 := by
  intro rSq hr hl u U f sigSq
  have hG : gramMatrix 1 U 0 0 = qNormSq u := by
    dsimp [gramMatrix, U, qMul, qConj, qNormSq]
    ring
  have hdiff : qNormSq (qAdd b (qScale (-1) q)) = rSq := by
    dsimp [rSq, qNormSq, qAdd, qScale]
    ring
  have hscale (s : K) (x : Quat K) : qNormSq (qScale s x) = s ^ 2 * qNormSq x := by
    dsimp [qNormSq, qScale]
    ring
  have hu : qNormSq u = lam ^ 2 / rSq := by
    dsimp only [u]
    rw [hscale, hdiff]
    field_simp [hr]
  have hsig : 1 + qNormSq u = (lam * lam + rSq) / rSq := by
    rw [hu]
    field_simp [hr]
    ring
  rw [trace_formula 1 f U (fun _ _ => rfl)]
  simp only [matTrace, matMul, Fin.sum_univ_one, hG]
  dsimp only [sigSq, f]
  rw [hsig, hu]
  field_simp [hr, hl]
  ring

end OMA.S_mo_486492.EnergyProof

open OMA.S_mo_486492.EnergyProof

theorem OMA.solution : type_of% @OMA.S_mo_486492.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ k f U e hf he
    exact pure_real_part k f U e hf he
  · intro R _ k f U hf
    exact trace_formula k f U hf
  · intro R _ k f O U _ hO
    exact gauge_invariance k f O U hO
  · exact bpst
  · constructor <;> decide
