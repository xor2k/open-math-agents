import OMAStatements.S_mo_387194
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

open OMA.S_mo_387194
open scoped BigOperators Kronecker Matrix

namespace OMA.Mo387194

private abbrev ringOf {R : Type} (r : CRing R) : CommRing R := by
  letI : Add R := ⟨r.add⟩
  letI : Mul R := ⟨r.mul⟩
  letI : Neg R := ⟨r.neg⟩
  letI : Zero R := ⟨r.zero⟩
  letI : One R := ⟨r.one⟩
  exact CommRing.ofMinimalAxioms r.add_assoc r.zero_add
    (fun a => (r.add_comm _ _).trans (r.add_neg a))
    r.mul_assoc r.mul_comm r.one_mul r.left_distrib

variable {R : Type} (r : CRing R) {n d : Nat}

private theorem sum_eq {m : Nat} (f : Fin m → R) :
    letI := ringOf r
    finSum r f = ∑ i, f i := by
  let _ := ringOf r
  induction m with
  | zero => simp [finSum]; rfl
  | succ m ih => rw [Fin.sum_univ_castSucc]; exact congrArg (fun x => r.add x (f (Fin.last m))) (ih _)

private theorem one_eq :
    letI := ringOf r
    (matOne r : Mat n R) = (1 : Matrix (Fin n) (Fin n) R) := by
  let _ := ringOf r
  ext i j
  simp only [matOne, Matrix.one_apply]
  split <;> rfl

private theorem mul_eq (A B : Mat n R) :
    letI := ringOf r
    matMul r A B = Matrix.of A * Matrix.of B := by
  let _ := ringOf r
  ext i j
  rw [Matrix.mul_apply]
  exact sum_eq r (fun k => r.mul (A i k) (B k j))

private theorem vec_eq (A : Mat n R) (v : Fin n → R) :
    letI := ringOf r
    matVec r A v = Matrix.of A *ᵥ v := by
  let _ := ringOf r
  funext i
  exact sum_eq r (fun j => r.mul (A i j) (v j))

private theorem kmul_eq (A B : Matrix (Fin n × Fin d) (Fin n × Fin d) R) :
    letI := ringOf r
    kronMul r A B = A * B := by
  let _ := ringOf r
  ext i j
  simp only [kronMul, Matrix.mul_apply, Fintype.sum_prod_type, sum_eq]
  rfl

private theorem mul_one_raw (A : Mat n R) : matMul r A (matOne r) = A := by
  let _ := ringOf r
  rw [mul_eq]
  have h : Matrix.of (matOne r : Mat n R) = (1 : Matrix (Fin n) (Fin n) R) := one_eq r
  rw [h]
  exact mul_one (Matrix.of A)

private theorem one_mul_raw (A : Mat n R) : matMul r (matOne r) A = A := by
  let _ := ringOf r
  rw [mul_eq]
  have h : Matrix.of (matOne r : Mat n R) = (1 : Matrix (Fin n) (Fin n) R) := one_eq r
  rw [h]
  exact one_mul (Matrix.of A)

private theorem mul_zero_raw (A : Mat n R) : matMul r A (matZero r) = matZero r := by
  let _ := ringOf r
  exact (mul_eq r _ _).trans (mul_zero (Matrix.of A))

private theorem zero_mul_raw (A : Mat n R) : matMul r (matZero r) A = matZero r := by
  let _ := ringOf r
  exact (mul_eq r _ _).trans (zero_mul (Matrix.of A))

private theorem add_zero_raw (A : Mat n R) : matAdd r A (matZero r) = A := by
  let _ := ringOf r
  exact add_zero (Matrix.of A)

private theorem zero_add_raw (A : Mat n R) : matAdd r (matZero r) A = A := by
  let _ := ringOf r
  exact zero_add (Matrix.of A)

private theorem add_comm_raw (A B : Mat n R) : matAdd r A B = matAdd r B A := by
  funext i j
  exact r.add_comm _ _

private theorem inv_symm {A B : Mat n R} (h : IsMatInv r A B) : IsMatInv r B A :=
  ⟨h.2, h.1⟩

private theorem id_inv : IsMatInv r (matOne r : Mat n R) (matOne r) := by
  exact ⟨mul_one_raw r _, mul_one_raw r _⟩

private theorem map_inv (ρ : GLRep r n d) {A B : Mat n R} (h : IsMatInv r A B) :
    matMul r (ρ.map0 A) (ρ.map0 B) = matOne r := by
  rw [← ρ.map0_mul A B ⟨B, h⟩ ⟨A, inv_symm r h⟩, h.1, ρ.map0_one]

private theorem d_zero (ρ : GLRep r n d) : dRep ρ (matZero r) = matZero r := by
  exact congrArg DualMat.eps (ρ.mapDual_const (matOne r) ⟨_, id_inv r⟩)

private theorem d_add (ρ : GLRep r n d) (X Y : Mat n R) :
    dRep ρ (matAdd r X Y) = matAdd r (dRep ρ X) (dRep ρ Y) := by
  have hI (Z : Mat n R) : IsDualMatInv r ⟨matOne r, Z⟩ := ⟨_, id_inv r⟩
  have h := ρ.mapDual_mul ⟨matOne r, X⟩ ⟨matOne r, Y⟩ (hI X) (hI Y)
  have hm : dualMatMul r ⟨matOne r, X⟩ ⟨matOne r, Y⟩ =
      ⟨matOne r, matAdd r X Y⟩ := by
    change DualMat.mk (matMul r (matOne r) (matOne r))
      (matAdd r (matMul r (matOne r) Y) (matMul r X (matOne r))) = _
    rw [one_mul_raw, one_mul_raw, mul_one_raw, add_comm_raw r Y X]
  rw [hm] at h
  have he := congrArg DualMat.eps h
  change dRep ρ (matAdd r X Y) =
    matAdd r (matMul r (ρ.mapDual ⟨matOne r, X⟩).val (dRep ρ Y))
      (matMul r (dRep ρ X) (ρ.mapDual ⟨matOne r, Y⟩).val) at he
  rw [ρ.mapDual_val _ (hI X), ρ.mapDual_val _ (hI Y)] at he
  simpa only [DualMat.val, ρ.map0_one, one_mul_raw, mul_one_raw,
    add_comm_raw r (dRep ρ Y) (dRep ρ X)] using he

private theorem d_scale (ρ : GLRep r n d) (c : R) (X : Mat n R) :
    dRep ρ (matScale r c X) = matScale r c (dRep ρ X) := by
  exact congrArg DualMat.eps (ρ.mapDual_scale c ⟨matOne r, X⟩ ⟨_, id_inv r⟩)

private theorem d_sum (ρ : GLRep r n d) {m : Nat} (F : Fin m → Mat n R) :
    dRep ρ (matFinSum r F) = matFinSum r (fun i => dRep ρ (F i)) := by
  induction m with
  | zero => exact d_zero r ρ
  | succ m ih =>
    change dRep ρ (matAdd r (matFinSum r (fun i : Fin m => F i.castSucc)) (F (Fin.last m))) =
      matAdd r (matFinSum r (fun i : Fin m => dRep ρ (F i.castSucc))) (dRep ρ (F (Fin.last m)))
    rw [d_add, ih]

private theorem log_left (ρ : GLRep r n d) {A S : Mat n R} (X : Mat n R)
    (h : IsMatInv r A S) :
    matMul r (ρ.map0 S) (ρ.mapDual ⟨A, X⟩).eps = dRep ρ (matMul r S X) := by
  have he := congrArg DualMat.eps
    (ρ.mapDual_mul ⟨S, matZero r⟩ ⟨A, X⟩ ⟨A, inv_symm r h⟩ ⟨S, h⟩)
  rw [ρ.mapDual_const S ⟨A, inv_symm r h⟩] at he
  change (ρ.mapDual ⟨matMul r S A, matAdd r (matMul r S X) (matMul r (matZero r) A)⟩).eps =
    matAdd r (matMul r (ρ.map0 S) (ρ.mapDual ⟨A, X⟩).eps)
      (matMul r (matZero r) (ρ.mapDual ⟨A, X⟩).val) at he
  rw [h.2] at he
  simpa only [zero_mul_raw, add_zero_raw, dRep] using he.symm

private theorem log_right (ρ : GLRep r n d) {A S : Mat n R} (X : Mat n R)
    (h : IsMatInv r A S) :
    matMul r (ρ.mapDual ⟨A, X⟩).eps (ρ.map0 S) = dRep ρ (matMul r X S) := by
  let _ := ringOf r
  have he := congrArg DualMat.eps
    (ρ.mapDual_mul ⟨A, X⟩ ⟨S, matZero r⟩ ⟨S, h⟩ ⟨A, inv_symm r h⟩)
  rw [ρ.mapDual_const S ⟨A, inv_symm r h⟩] at he
  change (ρ.mapDual ⟨matMul r A S, matAdd r (matMul r A (matZero r)) (matMul r X S)⟩).eps =
    matAdd r (matMul r (ρ.mapDual ⟨A, X⟩).val (matZero r))
      (matMul r (ρ.mapDual ⟨A, X⟩).eps (ρ.map0 S)) at he
  rw [h.1] at he
  simpa only [mul_zero_raw, zero_add_raw, dRep] using he.symm

private theorem shimura (ρ : GLRep r n d) {A S : Mat n R} (X : Mat n R)
    (h : IsMatInv r A S) (f₀ f₁ : Fin d → R) :
    maassShimura ρ A X S f₀ f₁ =
      vecAdd r f₁ (matVec r (dRep ρ (matMul r S X)) f₀) := by
  let _ := ringOf r
  have hv := ρ.mapDual_val ⟨A, X⟩ ⟨S, h⟩
  have h₀ : Matrix.of (ρ.map0 S) * Matrix.of (ρ.map0 A) = 1 :=
    (mul_eq r _ _).symm.trans ((map_inv r ρ (inv_symm r h)).trans (one_eq r))
  have h₁ : Matrix.of (ρ.map0 S) * Matrix.of (ρ.mapDual ⟨A, X⟩).eps =
      Matrix.of (dRep ρ (matMul r S X)) :=
    (mul_eq r _ _).symm.trans (log_left r ρ X h)
  simp only [maassShimura, hv, vec_eq]
  change Matrix.of (ρ.map0 S) *ᵥ
      ((Matrix.of (ρ.map0 A) *ᵥ f₁) + (Matrix.of (ρ.mapDual ⟨A, X⟩).eps *ᵥ f₀)) =
    f₁ + (Matrix.of (dRep ρ (matMul r S X)) *ᵥ f₀)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₀, h₁, Matrix.one_mulVec]

private theorem left_basis (S : Mat n R) (i j : Fin n) :
    matMul r S (matE r i j) = matFinSum r (fun l => matScale r (S l i) (matE r l j)) := by
  let _ := ringOf r
  funext a b
  simp only [matMul, matFinSum, matScale, matE, sum_eq]
  change (∑ k : Fin n, S a k * (if k = i ∧ b = j then 1 else 0)) =
    ∑ k : Fin n, S k i * (if a = k ∧ b = j then 1 else 0)
  by_cases hb : b = j
  · simp [hb, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hb]

private theorem right_basis (S : Mat n R) (i j : Fin n) :
    matMul r (matE r i j) S = matFinSum r (fun l => matScale r (S j l) (matE r i l)) := by
  let _ := ringOf r
  funext a b
  simp only [matMul, matFinSum, matScale, matE, sum_eq]
  change (∑ k : Fin n, (if a = i ∧ k = j then 1 else 0) * S k b) =
    ∑ k : Fin n, S j k * (if a = i ∧ b = k then 1 else 0)
  by_cases ha : a = i
  · simp [ha, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [ha]

private theorem mul_add_raw (A B C : Mat n R) :
    matMul r A (matAdd r B C) = matAdd r (matMul r A B) (matMul r A C) := by
  let _ := ringOf r
  funext i j
  simp only [matMul, matAdd, sum_eq]
  change (∑ k : Fin n, A i k * (B k j + C k j)) =
    (∑ k : Fin n, A i k * B k j) + ∑ k : Fin n, A i k * C k j
  simp only [mul_add, Finset.sum_add_distrib]

private theorem add_mul_raw (A B C : Mat n R) :
    matMul r (matAdd r A B) C = matAdd r (matMul r A C) (matMul r B C) := by
  let _ := ringOf r
  funext i j
  simp only [matMul, matAdd, sum_eq]
  change (∑ k : Fin n, (A i k + B i k) * C k j) =
    (∑ k : Fin n, A i k * C k j) + ∑ k : Fin n, B i k * C k j
  simp only [add_mul, Finset.sum_add_distrib]

private theorem sum_add_raw {m : Nat} (F G : Fin m → Mat n R) :
    matAdd r (matFinSum r F) (matFinSum r G) =
      matFinSum r (fun l => matAdd r (F l) (G l)) := by
  let _ := ringOf r
  funext a b
  simp only [matFinSum, matAdd, sum_eq]
  exact (Finset.sum_add_distrib (f := fun l => F l a b) (g := fun l => G l a b)).symm

private theorem tensor_rule {m d₁ d₂ : Nat} (ρ₁ : GLRep r m d₁) (ρ₂ : GLRep r n d₂)
    {A S : Mat m R} {B T : Mat n R} (X : Mat m R) (Y : Mat n R)
    (hA : IsMatInv r A S) (hB : IsMatInv r B T) :
    kronMul r (kronMat r (ρ₁.map0 S) (ρ₂.map0 T))
      (kronDualEps r (ρ₁.mapDual ⟨A, X⟩) (ρ₂.mapDual ⟨B, Y⟩)) =
    kronAdd r (kronMat r (dRep ρ₁ (matMul r S X)) (matOne r))
      (kronMat r (matOne r) (dRep ρ₂ (matMul r T Y))) := by
  let _ := ringOf r
  let P := Matrix.of (ρ₁.map0 S)
  let Q := Matrix.of (ρ₂.map0 T)
  let U := Matrix.of (ρ₁.map0 A)
  let V := Matrix.of (ρ₂.map0 B)
  let D := Matrix.of (ρ₁.mapDual ⟨A, X⟩).eps
  let E := Matrix.of (ρ₂.mapDual ⟨B, Y⟩).eps
  let L := Matrix.of (dRep ρ₁ (matMul r S X))
  let M := Matrix.of (dRep ρ₂ (matMul r T Y))
  have hU : P * U = 1 :=
    (mul_eq r _ _).symm.trans ((map_inv r ρ₁ (inv_symm r hA)).trans (one_eq r))
  have hV : Q * V = 1 :=
    (mul_eq r _ _).symm.trans ((map_inv r ρ₂ (inv_symm r hB)).trans (one_eq r))
  have hD : P * D = L := (mul_eq r _ _).symm.trans (log_left r ρ₁ X hA)
  have hE : Q * E = M := (mul_eq r _ _).symm.trans (log_left r ρ₂ Y hB)
  have heq : (P ⊗ₖ Q) * (D ⊗ₖ V + U ⊗ₖ E) =
      (L ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) R)) +
        ((1 : Matrix (Fin d₁) (Fin d₁) R) ⊗ₖ M) := by
    rw [mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hU, hV, hD, hE]
  have h₁ : Matrix.of (matOne r : Mat d₁ R) = 1 := one_eq r
  have h₂ : Matrix.of (matOne r : Mat d₂ R) = 1 := one_eq r
  rw [← h₁, ← h₂] at heq
  unfold kronDualEps
  rw [ρ₁.mapDual_val ⟨A, X⟩ ⟨S, hA⟩, ρ₂.mapDual_val ⟨B, Y⟩ ⟨T, hB⟩]
  exact (kmul_eq r _ _).trans heq

private theorem int_pow_one (k : Nat) : natPow intRing 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change natPow intRing 1 k * 1 = 1
    rw [ih, mul_one]

private theorem weight_deriv (k : Nat) (X : Mat 1 Int) :
    dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0 := by
  cases k with
  | zero =>
    change (0 : Int) = 0 * X 0 0
    rw [zero_mul]
  | succ k =>
    change Int.ofNat (k + 1) * natPow intRing 1 k * X 0 0 =
      Int.ofNat (k + 1) * X 0 0
    rw [int_pow_one, mul_one]

private theorem weight_shimura (k : Nat) (A S : Mat 1 Int) (f₀ f₁ : Fin 1 → Int)
    (h : IsMatInv intRing A S) :
    maassShimura (weightKRep k) A (matOne intRing) S f₀ f₁ 0 =
      f₁ 0 + Int.ofNat k * S 0 0 * f₀ 0 := by
  rw [shimura intRing _ _ h, mul_one_raw]
  change f₁ 0 + (0 + dRep (weightKRep k) S 0 0 * f₀ 0) = _
  rw [zero_add, weight_deriv]

private theorem witness_inv : IsMatInv intRing witnessG0 witnessS0 := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide

private theorem witness_ne :
    matMul intRing witnessS0 (matE intRing (1 : Fin 2) 0) ≠
      matMul intRing (matE intRing (1 : Fin 2) 0) witnessS0 := by
  intro h
  have h₀ : (1 : Int) = 0 := congrFun (congrFun h 0) 0
  exact one_ne_zero h₀

end OMA.Mo387194

open OMA.Mo387194

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  refine ⟨?_, ?_, ?_, weight_deriv, weight_shimura, witness_inv, witness_ne⟩
  · intro R r n d ρ
    refine ⟨d_add r ρ, d_scale r ρ, ?_⟩
    intro A X S h
    exact ⟨log_left r ρ X h, log_right r ρ X h, shimura r ρ X h⟩
  · intro R r n d ρ A S h
    have left (i j : Fin n) :
        dRep ρ (matMul r S (matE r i j)) =
          matFinSum r (fun l => matScale r (S l i) (dRep ρ (matE r l j))) := by
      rw [left_basis, d_sum]
      simp only [d_scale]
    have right (i j : Fin n) :
        dRep ρ (matMul r (matE r i j) S) =
          matFinSum r (fun l => matScale r (S j l) (dRep ρ (matE r i l))) := by
      rw [right_basis, d_sum]
      simp only [d_scale]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      rw [log_left r ρ _ h, left]
    · intro i
      rw [log_left r ρ _ h, left]
    · intro i j
      rw [log_left r ρ _ h, mul_add_raw, d_add, left, left, sum_add_raw]
    · intro hs i j
      rw [log_right r ρ _ h, add_mul_raw, d_add, right, right, sum_add_raw]
      simp only [hs j, hs i]
  · intro R r m n d₁ d₂ ρ₁ ρ₂ A X S B Y T hA hB
    exact tensor_rule r ρ₁ ρ₂ X Y hA hB
