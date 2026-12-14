import OMAStatements.S_mo_402953
import Mathlib

open OMA.S_mo_402953
namespace FusionProof

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] (F : FusionDatum I)

lemma rot (i j k : I) :
    F.coeff i j (F.dual k) = F.coeff j k (F.dual i) := by
  have h := F.assoc i j k F.unit
  have hd : ∀ r, i = F.dual r ↔ r = F.dual i :=
    fun r => ⟨fun e => by rw [e, F.dual_dual], fun e => by rw [e, F.dual_dual]⟩
  simpa [F.frobenius_unit, hd, mul_ite] using h

lemma basisMul (i : I) (y : I → K) (k : I) :
    fMul F (fBasis i) y k = ∑ j, y j * (F.coeff i j k : K) := by
  simp [fMul, fBasis, ite_mul]

lemma cas (k : I) :
    fCasimir F k = ∑ i, (F.coeff i (F.dual i) k : K) := by
  simp [fCasimir, basisMul, fBasis, ite_mul]

lemma centralNat (i k : I) :
    (∑ t, (∑ a, F.coeff a (F.dual a) t) * F.coeff i t k) =
    ∑ t, (∑ r, F.coeff r (F.dual r) t) * F.coeff t i k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun t r =>
    F.coeff r (F.dual r) t * F.coeff t i k)]
  simp_rw [← F.assoc i, F.assoc _ _ i k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  let e : I ≃ I := ⟨F.dual, F.dual, F.dual_dual, F.dual_dual⟩
  refine Fintype.sum_equiv e _ _ fun a => ?_
  change _ = F.coeff (F.dual r) i (F.dual a) * F.coeff r (F.dual a) k
  rw [rot F (F.dual r) i a, F.dual_dual]

lemma central (x : I → K) :
    fMul F x (fCasimir F) = fMul F (fCasimir F) x := by
  funext k
  simp only [fMul, cas]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Nat.cast : ℕ → K) (centralNat F i k)
  push_cast at h
  conv_rhs => arg 2; ext t; rw [mul_comm _ (x i)]
  simp only [mul_assoc, ← Finset.mul_sum, h]

lemma pairing (x y : I → K) :
    fTrace F (fMul F x y) = ∑ j, x (F.dual j) * y j := by
  unfold fTrace fMul
  rw [Finset.sum_comm]
  simp [F.frobenius_unit, mul_ite]

lemma triple (i : I) (x y : I → K) :
    fTrace F (fMul F (fMul F (fBasis i) x) y) = fMul F x y (F.dual i) := by
  rw [pairing]
  simp only [basisMul, Finset.sum_mul, rot F i]
  rw [Finset.sum_comm]
  simp [fMul, mul_assoc, mul_comm, mul_left_comm]

lemma oneDim (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i, χ.val i * χ.val (F.dual i) := by
  have he (i : I) : χ.val (F.dual i) * fTrace F E.idem = E.idem i := by
    have h := pairing F (fBasis (F.dual i)) E.idem
    rw [E.absorb_left] at h
    have hd : Function.Injective F.dual := Function.Involutive.injective F.dual_dual
    simpa [fTrace, fSmul, charEval, fBasis, hd.eq_iff, ite_mul] using h
  unfold formalCodegree1
  apply mul_right_cancel₀ E.trace_ne_zero
  rw [inv_mul_cancel₀ E.trace_ne_zero, Finset.sum_mul]
  simp_rw [mul_assoc, he]
  simpa [charEval, mul_comm] using E.eval_eq_one.symm

variable {d : ℕ} (B : MatrixBlock F d (K := K))

lemma expand (x : I → K) (p q : Fin d) :
    B.rho x p q = ∑ i, x i * B.rho (fBasis i) p q := by
  let L : (I → K) →ₗ[K] Matrix (Fin d) (Fin d) K :=
    { toFun := B.rho
      map_add' := B.rho_add
      map_smul' := B.rho_smul }
  have hx : x = ∑ i, x i • (fBasis i : I → K) := by
    funext j
    simp [Finset.sum_apply, fBasis, mul_ite]
  change L x p q = _
  conv_lhs => rw [hx, map_sum]
  simp [Matrix.sum_apply]
  rfl

lemma entry (i : I) (l q : Fin d) :
    B.rho (fBasis (F.dual i)) l q =
      B.codegree * B.sigma (Matrix.single q l 1) i := by
  have h := B.trace_formula
    (fMul F (fBasis (F.dual i)) (B.sigma (Matrix.single q l 1)))
  rw [triple, F.dual_dual, B.sigma_idem, B.rho_mul, B.rho_sigma,
    Matrix.trace_mul_single] at h
  simpa using h.symm

lemma block :
    B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  let L : (I → K) →ₗ[K] Matrix (Fin d) (Fin d) K :=
    { toFun := B.rho
      map_add' := B.rho_add
      map_smul' := B.rho_smul }
  have hc : B.rho (fCasimir F) =
      ∑ i, B.rho (fBasis i) * B.rho (fBasis (F.dual i)) := by
    simp_rw [← B.rho_mul]
    change L (fCasimir F) = ∑ i, L _
    rw [← map_sum]
    congr 1
    funext k
    simp [Finset.sum_apply, fCasimir]
  rw [hc]
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  have hs (l : Fin d) :
      (∑ i, B.rho (fBasis i) p l * B.rho (fBasis (F.dual i)) l q) =
      B.codegree * (1 : Matrix (Fin d) (Fin d) K) p q := by
    have h := expand F B (B.sigma (Matrix.single q l 1)) p l
    rw [B.rho_sigma] at h
    simp_rw [entry F B, mul_comm (B.rho _ p l), mul_assoc, ← Finset.mul_sum, ← h]
    simp [Matrix.single_apply, Matrix.one_apply, eq_comm]
  simp [hs, nsmul_eq_mul, mul_assoc]

end FusionProof

open FusionProof

theorem OMA.solution : type_of% @OMA.S_mo_402953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ F K _ x
    exact central F x
  · intro I _ _ F K _ χ E
    exact oneDim F χ E
  · intro I _ _ F χ E h
    constructor
    · apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (χ.val i))
      exact ⟨F.unit, Finset.mem_univ _, by simp [χ.unit_eq]⟩
    · rw [oneDim F χ E, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h]
      exact (Complex.mul_conj _).symm
  · intro I _ _ F K _ d B
    exact block F B
  · intro G _ _ _ K _ _
    constructor
    · funext k
      rw [cas]
      simp [groupFusionDatum, fSmul, fBasis, eq_comm, nsmul_eq_mul]
    · simp [formalCodegree1, fTrace, trivialGroupSummand]
