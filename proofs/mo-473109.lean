import OMAStatements.S_mo_473109

open MvPolynomial
open scoped BigOperators

private noncomputable def pencil {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → Matrix (Fin m) (Fin m) R) : MvPolynomial (Fin m) R :=
  (Matrix.of fun i j => ∑ k, X k * C (A k i j)).det

-- adapted from `eval_pencil` in proofs/mo-354536.lean
private lemma eval_pencil {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → Matrix (Fin m) (Fin m) R) (x : Fin m → R) :
    eval x (pencil A) = (∑ k, x k • A k).det := by
  rw [pencil, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map, Matrix.sum_apply, Matrix.smul_apply]

private lemma pencil_isHomogeneous {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → Matrix (Fin m) (Fin m) R) : (pencil A).IsHomogeneous m := by
  classical
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
    Matrix.of fun i j => ∑ k, X k * C (A k i j)
  have hM (i j : Fin m) : (M i j).IsHomogeneous 1 := by
    change (∑ k : Fin m, X k * C (A k i j)).IsHomogeneous 1
    apply IsHomogeneous.sum
    intro k _
    rw [mul_comm]
    exact isHomogeneous_C_mul_X _ _
  change M.det.IsHomogeneous m
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hprod : (∏ i, M (σ i) i).IsHomogeneous m := by
    simpa using IsHomogeneous.prod Finset.univ (fun i => M (σ i) i) (fun _ => 1)
      (fun i _ => hM (σ i) i)
  rw [← map_intCast (C : R →+* MvPolynomial (Fin m) R)]
  exact hprod.C_mul _

/-- The norm of a generic element of the degree `n + 1` extension gives the form. -/
theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  intro p n hp
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p (n + 1))
    (GaloisField.finrank p (Nat.succ_ne_zero n))
  let A (k : Fin (n + 1)) := Algebra.leftMulMatrix b (b k)
  have heval (x : Fin (n + 1) → ZMod p) :
      eval x (pencil A) = Algebra.norm (ZMod p) (b.equivFun.symm x) := by
    rw [eval_pencil, Algebra.norm_eq_matrix_det b, b.equivFun_symm_apply, map_sum]
    congr 1
    simp only [A, map_smul]
  have hnonzero (x : Fin (n + 1) → ZMod p) (hx : x ≠ 0) : eval x (pencil A) ≠ 0 := by
    rw [heval, Algebra.norm_ne_zero_iff]
    intro hz
    apply hx
    apply b.equivFun.symm.injective
    rw [hz, map_zero]
  refine ⟨n + 1, pencil A, Nat.succ_pos n, pencil_isHomogeneous A, ?_, hnonzero⟩
  intro hP
  have hones : (fun _ : Fin (n + 1) => (1 : ZMod p)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  exact hnonzero _ hones (by rw [hP, map_zero])
