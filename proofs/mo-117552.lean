import OMAStatements.S_mo_117552
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.GroupWithZero.Basic

namespace OMA.S_mo_117552_Proof

open OMA.S_mo_117552

private lemma part1 {K : Type*} [CommRing K] (a b : K) :
    matDet (steinbergSec a b) = 1 ∧
    adjQuot (steinbergSec a b) = (a, b) ∧
    matDet (cyclicBasis (steinbergSec a b) vecE3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matDet, steinbergSec, Fin.val_two]
  · simp [adjQuot, matTr, matTr2, steinbergSec, Fin.val_two]
  · simp [matDet, cyclicBasis, matVec, vecE3, steinbergSec, Fin.val_two]

private lemma part2a {K : Type*} [CommRing K] (M : Mat3 K) :
    ∀ i j : Fin 3,
      matMul M (matMul M M) i j - matTr M * matMul M M i j +
      matTr2 M * M i j - matDet M * matId i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matMul, matTr, matTr2, matDet, matId] <;> ring

private lemma part2b {K : Type*} [CommRing K] (M : Mat3 K)
    (hdet : matDet M = 1) (v : Fin 3 → K) :
    matDet (conjMat M v) = matDet (cyclicBasis M v) ∧
    matMul M (conjMat M v) = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) := by
  refine ⟨?_, ?_⟩
  · simp [matDet, conjMat, cyclicBasis, matVec, matTr]
    ring
  · funext i j
    fin_cases j
    · fin_cases i <;>
        simp [matMul, conjMat, matVec, matTr, steinbergSec, Fin.val_two] <;> ring
    · have hdiff :
          matMul M (conjMat M v) i 1 -
            matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 1 =
          (matDet M - 1) * v i := by
        fin_cases i <;>
          simp [matMul, conjMat, matVec, matTr, matTr2, steinbergSec, matDet, Fin.val_two] <;> ring
      rw [hdet, sub_self, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    · fin_cases i <;>
        simp [matMul, conjMat, matVec, matTr, matTr2, steinbergSec, Fin.val_two] <;> ring

private lemma part3 {K : Type*} [CommRing K] (q : ℕ) (a b : K) :
    matDet (popovMat q a b) = 1 ∧
    adjQuot (popovMat q a b) = (a ^ q, b + a * (a ^ q - a)) ∧
    matDet (cyclicBasis (popovMat q a b) vecE3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matDet, popovMat, Fin.val_two]
  · simp [adjQuot, matTr, matTr2, popovMat, Fin.val_two]
    ring
  · simp [matDet, cyclicBasis, matVec, vecE3, popovMat, Fin.val_two]

private lemma part4 {K : Type*} [Field K] (p d : ℕ)
    (hsub : ∀ x y : K, (x - y) ^ p = x ^ p - y ^ p)
    (hsurj : ∀ y : K, ∃ x : K, x ^ p = y) :
    Function.Bijective (fun ab : K × K => adjQuot (popovMat (p ^ d) ab.1 ab.2)) := by
  have heq : (fun ab : K × K => adjQuot (popovMat (p ^ d) ab.1 ab.2)) =
      (fun ab : K × K => (ab.1 ^ (p ^ d), ab.2 + ab.1 * (ab.1 ^ (p ^ d) - ab.1))) :=
    funext fun ab => (part3 (p ^ d) ab.1 ab.2).2.1
  rw [heq]
  have hbij_p : Function.Bijective (fun x : K => x ^ p) := by
    refine ⟨?_, hsurj⟩
    intro x y hxy
    change x ^ p = y ^ p at hxy
    have h0 : (x - y) ^ p = 0 := by rw [hsub, hxy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  have hiter : ∀ (n : ℕ) (x : K), (fun z : K => z ^ p)^[n] x = x ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
  have hbij_q : Function.Bijective (fun x : K => x ^ (p ^ d)) := by
    have hf : (fun x : K => x ^ (p ^ d)) = (fun z : K => z ^ p)^[d] :=
      funext fun x => (hiter d x).symm
    rw [hf]
    exact hbij_p.iterate d
  refine ⟨?_, ?_⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [Prod.mk.injEq] at h
    have ha : a1 = a2 := hbij_q.1 h.1
    subst ha
    exact Prod.ext rfl (add_right_cancel h.2)
  · intro ⟨u, v⟩
    obtain ⟨a, ha⟩ := hbij_q.2 u
    refine ⟨(a, v - a * (u - a)), ?_⟩
    change a ^ (p ^ d) = u at ha
    simp [ha]

private lemma part5 {K : Type*} [Field K] (p d : ℕ) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hp0 : (p : K) = 0) :
    (∀ g : List K, compPowCoeff g (p ^ d) 1 ≠ (1 : K)) ∧
    (∀ a : K, ((p ^ d : ℕ) : K) * a ^ (p ^ d - 1) * (1 : K) - 0 = 0) := by
  refine ⟨?_, ?_⟩
  · intro g
    have hpd : p ≤ p ^ d := Nat.le_self_pow (by omega) p
    have hq : 1 < p ^ d := by omega
    simp [compPowCoeff, Nat.mod_eq_of_lt hq]
  · intro a
    have hd0 : d ≠ 0 := by omega
    simp [Nat.cast_pow, hp0, zero_pow hd0]

end OMA.S_mo_117552_Proof

theorem OMA.solution : type_of% @OMA.S_mo_117552.main :=
  ⟨fun {_} _ a b => OMA.S_mo_117552_Proof.part1 a b,
   fun {_} _ M => ⟨OMA.S_mo_117552_Proof.part2a M, fun hdet v => OMA.S_mo_117552_Proof.part2b M hdet v⟩,
   fun {_} _ q a b => OMA.S_mo_117552_Proof.part3 q a b,
   fun {_} _ p d _ _ hsub hsurj => OMA.S_mo_117552_Proof.part4 p d hsub hsurj,
   fun {_} _ p d hp hd hp0 => OMA.S_mo_117552_Proof.part5 p d hp hd hp0⟩
