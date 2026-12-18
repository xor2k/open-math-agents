import OMAStatements.S_mo_282262
import Mathlib

namespace OMA.S_mo_282262.Proof
open OMA.S_mo_282262 Matrix

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n+1, f => by rw [Fin.sum_univ_castSucc, finSum, finSum_eq]; rfl

theorem of_matMul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i k; simp [matMul, finSum_eq, Matrix.mul_apply]

theorem of_matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) :
    matVec A v = Matrix.of A *ᵥ v := by
  funext i; simp [matVec, finSum_eq, Matrix.mulVec, dotProduct]

theorem of_idMat (n : Nat) : Matrix.of (idMat n) = (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j; simp [idMat, Matrix.one_apply, Fin.ext_iff]

end OMA.S_mo_282262.Proof

open OMA.S_mo_282262 OMA.S_mo_282262.Proof Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_282262.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c C₁ C₂ Φ Ψ h
    have hc : ∀ k, Matrix.of (Φ.map k) * Matrix.of (C₁.d k)
        = Matrix.of (C₂.d k) * Matrix.of (Φ.map (k+1)) := fun k => by
      rw [← of_matMul, ← of_matMul]
      exact congrArg _ (funext fun i => funext fun j => Φ.comm k i j)
    have hQP : ∀ k, Matrix.of (Ψ.map k) * Matrix.of (Φ.map k) = 1 := fun k => by
      rw [← of_matMul, ← of_idMat]
      exact congrArg _ (funext fun i => funext fun j => h.1 k i j)
    have hPQ : ∀ k, Matrix.of (Φ.map k) * Matrix.of (Ψ.map k) = 1 := fun k => by
      rw [← of_matMul, ← of_idMat]
      exact congrArg _ (funext fun i => funext fun j => h.2 k i j)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k v hv
      cases k with
      | zero => trivial
      | succ k =>
        have hv' : Matrix.of (C₁.d k) *ᵥ v = 0 := funext fun i => by
          rw [← of_matVec]; exact hv i
        show ∀ i, _
        intro i
        simp only [of_matVec, mulVec_mulVec, ← hc]
        rw [← mulVec_mulVec, hv', mulVec_zero]; rfl
    · rintro k v ⟨w, hw⟩
      have hw' : Matrix.of (C₁.d k) *ᵥ w = v := funext fun i => by
        rw [← of_matVec]; exact hw i
      refine ⟨matVec (Φ.map (k+1)) w, fun i => ?_⟩
      simp only [of_matVec, mulVec_mulVec, ← hc]
      rw [← mulVec_mulVec, hw']
    · rintro k v w ⟨u, hu⟩
      have hu' : Matrix.of (C₁.d k) *ᵥ u = v - w := funext fun i => by
        rw [← of_matVec]; exact hu i
      refine ⟨matVec (Φ.map (k+1)) u, fun i => ?_⟩
      simp only [of_matVec, mulVec_mulVec, ← hc]
      rw [← mulVec_mulVec, hu', mulVec_sub]; rfl
    · intro k v i
      simp only [of_matVec, mulVec_mulVec, hQP, one_mulVec]
    · intro k v i
      simp only [of_matVec, mulVec_mulVec, hPQ, one_mulVec]
  · intro c C F
    have hl : ∀ k, Matrix.of (F.inv k) * Matrix.of (F.fwd k) = 1 := fun k => by
      rw [← of_matMul, ← of_idMat]
      exact congrArg _ (funext fun i => funext fun j => F.left_inv k i j)
    have hr : ∀ k, Matrix.of (F.fwd k) * Matrix.of (F.inv k) = 1 := fun k => by
      rw [← of_matMul, ← of_idMat]
      exact congrArg _ (funext fun i => funext fun j => F.right_inv k i j)
    have hd : ∀ k, Matrix.of (C.d k) * Matrix.of (C.d (k+1)) = 0 := fun k => by
      rw [← of_matMul]
      ext i j
      exact C.d_sq_zero k i j
    refine ⟨⟨conjDiff C F, fun k i j => ?_⟩, fun k i j => rfl,
      ⟨F.fwd, fun k i j => ?_⟩, ⟨F.inv, fun k i j => ?_⟩, F.left_inv, F.right_inv⟩
    · have : Matrix.of (matMul (conjDiff C F k) (conjDiff C F (k+1))) = 0 := by
        simp only [conjDiff, of_matMul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.of (F.inv (k+1))), hl, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.of (C.d k)), hd, Matrix.zero_mul, Matrix.mul_zero]
      exact congrFun (congrFun this i) j
    · have : Matrix.of (matMul (F.fwd k) (C.d k))
          = Matrix.of (matMul (conjDiff C F k) (F.fwd (k+1))) := by
        simp only [conjDiff, of_matMul, Matrix.mul_assoc]
        rw [hl, Matrix.mul_one]
      exact congrFun (congrFun this i) j
    · have : Matrix.of (matMul (F.inv k) (conjDiff C F k))
          = Matrix.of (matMul (C.d k) (F.inv (k+1))) := by
        simp only [conjDiff, of_matMul]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul]
      exact congrFun (congrFun this i) j
  · intro c
    constructor
    · intro hlac C₁ C₂ k i j
      rcases hlac k with h | h
      · exact absurd i.isLt (by omega)
      · exact absurd j.isLt (by omega)
    · intro h
      by_contra hn
      unfold IsLacunary at hn
      push_neg at hn
      obtain ⟨k, hk1, hk2⟩ := hn
      let C₁ : MorseComplex c := ⟨fun _ _ _ => 0, fun m i j => by simp [matMul, finSum_eq]⟩
      let C₂ : MorseComplex c :=
        ⟨fun m i j => if m = k ∧ i.val = 0 ∧ j.val = 0 then 1 else 0, fun m i j => by
          rw [matMul, finSum_eq]
          apply Finset.sum_eq_zero
          intro l _
          by_cases hm : m = k
          · subst hm; simp
          · simp [hm]⟩
      have := h C₁ C₂ k ⟨0, by omega⟩ ⟨0, by omega⟩
      simp [C₁, C₂, SameDifferential] at this
  · intro c C₁ C₂ Φ hid k i j
    have e1 : ∀ m, Φ.map m = idMat (c m) := fun m => funext fun i => funext fun j => hid m i j
    have := Φ.comm k i j
    rw [e1, e1] at this
    have h2 := congrFun (congrFun (of_matMul (idMat (c k)) (C₁.d k)) i) j
    have h3 := congrFun (congrFun (of_matMul (C₂.d k) (idMat (c (k+1)))) i) j
    rw [of_idMat] at h2 h3
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.of_apply] at h2 h3
    rw [← h2, ← h3]; exact this
  · intro c C F hC k i j
    have hz : Matrix.of (C.d k) = 0 := by ext i j; exact hC k i j
    have : Matrix.of (conjDiff C F k) = 0 := by
      simp only [conjDiff, of_matMul, hz, Matrix.mul_zero, Matrix.zero_mul]
    rw [hC k i j]
    exact congrFun (congrFun this i) j
