import OMAStatements.S_mo_99632
import Mathlib

open OMA.S_mo_99632

namespace CurveProof

variable {m n : Nat}

lemma sum_eq (f : Fin m → Int) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

lemma adj (φ : Fin m → Fin n) (D : Fin m → Int) (f : Fin n → Int) :
    divPair (pushDiv φ D) f = divPair D (fun i => f (φ i)) := by
  simp only [divPair, pushDiv, sum_eq, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma degree (φ : Fin m → Fin n) (D : Fin m → Int) :
    divDeg (pushDiv φ D) = divDeg D := by
  simpa [divPair, divDeg] using adj φ D (fun _ => 1)

lemma composite (M : FiniteCurveMap m n) (D : Fin n → Int) (Q : Fin n) :
    pushDiv M.toFun (pullDiv M.toFun M.ram D) Q = (M.deg : Int) * D Q := by
  rw [← M.fiber_deg Q]
  simp only [pushDiv, pullDiv, sum_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : M.toFun i = Q <;> simp [h]

lemma point (φ : Fin m → Fin n) (P : Fin m) (Q : Fin n) :
    pushDiv φ (deltaDiv P) Q = deltaDiv (φ P) Q := by
  have h := adj φ (deltaDiv P) (deltaDiv Q)
  simp only [divPair, sum_eq, deltaDiv, ite_mul, one_mul, zero_mul] at h
  simpa [mul_ite, deltaDiv, @eq_comm _ Q] using h

end CurveProof

open CurveProof

theorem OMA.solution : type_of% @OMA.S_mo_99632.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro m n M
    refine ⟨degree M.toFun, ?_, ?_, composite M, adj M.toFun, ?_⟩
    · intro P R Q
      rw [← point M.toFun P Q, ← point M.toFun R Q]
      simp only [pushDiv, sum_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : M.toFun i = Q <;> simp [h]
    · intro D
      rw [← degree M.toFun (pullDiv M.toFun M.ram D)]
      simp only [divDeg, sum_eq, composite, Finset.mul_sum]
    · intro D g
      let F := fun i => (M.ram i : Int) * g i
      change _ = divPair D (pushDiv M.toFun F)
      have symmPair (a b : Fin n → Int) : divPair a b = divPair b a := by
        simp [divPair, mul_comm]
      rw [symmPair, adj]
      unfold divPair
      congr 1
      funext i
      dsimp [pullDiv, F]
      ring
  · intro n σ τ h k D i
    have e (j : Fin n) : τ j = i ↔ j = σ i := by
      constructor
      · intro t
        rw [← t, k]
      · rintro rfl
        exact h i
    simp [pullDiv, pushDiv, sum_eq, e]
  · refine ⟨fun i => deltaDiv 1 i - deltaDiv 0 i, by decide, ?_⟩
    rintro ⟨_, q, h⟩
    change (1 : Int) = 5 * q at h
    omega
  · intro v
    ext <;> simp [phiShear, phiDual] <;> ring
  · intro v
    ext <;> simp [phiShear, phiDual] <;> ring
  · exact ⟨(1, 0), by decide⟩
