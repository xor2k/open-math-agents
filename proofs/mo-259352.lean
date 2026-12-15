import OMAStatements.S_mo_259352
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.ToricProof

open OMA.S_mo_259352

variable {n : Nat}

private lemma sum_eq (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

private lemma dual (n : Nat) (σ : RationalCone n) :
    IsSubmonoid n (InDualMonoid n σ) ∧ IsSaturated n (InDualMonoid n σ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v _
    simp [pairing, sum_eq]
  · intro u w hu hw v hv
    simpa only [pairing, sum_eq, add_mul, Finset.sum_add_distrib] using
      add_nonneg (hu v hv) (hw v hv)
  · intro d m hd hm v hv
    have h := hm v hv
    simp only [pairing, sum_eq, mul_assoc, ← Finset.mul_sum] at h
    rw [pairing, sum_eq]
    exact nonneg_of_mul_nonneg_right h (by omega : (0 : Int) < d)

private lemma cusp :
    IsSubmonoid 1 cuspidalMonoid ∧
    (∃ u v : LatticeVec 1, cuspidalMonoid u ∧ cuspidalMonoid v ∧
      u ⟨0, by omega⟩ - v ⟨0, by omega⟩ = 1) ∧
    ¬ IsSaturated 1 cuspidalMonoid ∧
    ∀ σ : RationalCone 1, ¬ (∀ m : LatticeVec 1, cuspidalMonoid m ↔ InDualMonoid 1 σ m) := by
  have hn : ¬ IsSaturated 1 cuspidalMonoid := by
    intro h
    exact (by unfold cuspidalMonoid; decide : ¬ cuspidalMonoid (fun _ => 1))
      (h 2 (fun _ => 1) (by decide) (Or.inr (by decide)))
  refine ⟨⟨Or.inl rfl, ?_⟩, ⟨fun _ => 3, fun _ => 2, ?_, ?_, rfl⟩, hn, ?_⟩
  · intro u v hu hv
    simp only [cuspidalMonoid] at hu hv ⊢
    omega
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · intro σ h
    apply hn
    intro d m hd hm
    exact (h m).mpr ((dual 1 σ).2 d m hd ((h _).mp hm))

private lemma id_vec (v : LatticeVec n) : matVec (idMat n) v = v := by
  funext i
  simp [matVec, idMat, sum_eq]

private lemma id_mul (A : IntMat n) : matMul (idMat n) A = A := by
  funext i j
  exact congrFun (id_vec (fun k => A k j)) i

private lemma mul_vec (A B : IntMat n) (v : LatticeVec n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul, sum_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma assoc (A B C : IntMat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  exact congrFun (mul_vec A B (fun k => C k j)) i

private def tr (A : IntMat n) : IntMat n := fun i j => A j i

private lemma tr_id : tr (idMat n) = idMat n := by
  funext i j
  simp [tr, idMat, eq_comm]

private lemma tr_mul (A B : IntMat n) :
    tr (matMul A B) = matMul (tr B) (tr A) := by
  funext i j
  simp [tr, matMul, mul_comm]

private lemma adjoint (A : IntMat n) (m v : LatticeVec n) :
    pairing n m (matVec A v) = pairing n (matVec (tr A) m) v := by
  simp only [pairing, matVec, tr, sum_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private def transposeGL (A : GLnZ n) : GLnZ n where
  mat := tr A.mat
  inv := tr A.inv
  mul_inv := by rw [← tr_mul, A.inv_mul, tr_id]
  inv_mul := by rw [← tr_mul, A.mul_inv, tr_id]

private def product (A B : GLnZ n) : GLnZ n where
  mat := matMul A.mat B.mat
  inv := matMul B.inv A.inv
  mul_inv := by rw [assoc, ← assoc B.mat, B.mul_inv, id_mul, A.mul_inv]
  inv_mul := by rw [assoc, ← assoc A.inv, A.inv_mul, id_mul, B.inv_mul]

private lemma mapped (A : GLnZ n) (σ : RationalCone n) (m : LatticeVec n) :
    InDualMonoid n (mapCone A σ) m ↔ InDualMonoid n σ (matVec (tr A.mat) m) := by
  simp [InDualMonoid, mapCone, adjoint]

private lemma same_iff (A : GLnZ n) (σ τ : RationalCone n) :
    SameCone n (mapCone A σ) τ ↔
      ∀ m, InDualMonoid n τ m ↔ InDualMonoid n σ (matVec (tr A.mat) m) := by
  unfold SameCone
  apply forall_congr'
  intro m
  rw [mapped]
  exact iff_comm

private lemma duality (n : Nat) (F G : Fan n) :
    ToricIsoData n F G ↔ FanEquivGL n F G := by
  simp only [FanEquivGL, same_iff, ToricIsoData]
  constructor <;> rintro ⟨A, h⟩ <;> exact ⟨transposeGL A, h⟩

private lemma equivalence (n : Nat) :
    (∀ F : Fan n, FanEquivGL n F F) ∧
    (∀ F G : Fan n, FanEquivGL n F G → FanEquivGL n G F) ∧
    (∀ F G H : Fan n, FanEquivGL n F G → FanEquivGL n G H → FanEquivGL n F H) := by
  simp only [← duality]
  refine ⟨?_, ?_, ?_⟩
  · intro F
    refine ⟨⟨idMat n, idMat n, id_mul _, id_mul _⟩, ?_, ?_⟩ <;>
      exact fun σ hs => ⟨σ, hs, fun m => by rw [id_vec]⟩
  · rintro F G ⟨A, hf, hg⟩
    have rev (σ τ : RationalCone n)
        (h : ∀ m, InDualMonoid n τ m ↔ InDualMonoid n σ (matVec A.mat m)) :
        ∀ m, InDualMonoid n σ m ↔ InDualMonoid n τ (matVec A.inv m) := by
      intro m
      rw [h, ← mul_vec, A.mul_inv, id_vec]
    refine ⟨⟨A.inv, A.mat, A.inv_mul, A.mul_inv⟩, ?_, ?_⟩
    · intro τ ht
      obtain ⟨σ, hs, h⟩ := hg τ ht
      exact ⟨σ, hs, rev σ τ h⟩
    · intro σ hs
      obtain ⟨τ, ht, h⟩ := hf σ hs
      exact ⟨τ, ht, rev σ τ h⟩
  · rintro F G H ⟨A, af, ag⟩ ⟨B, bg, bh⟩
    refine ⟨product A B, ?_, ?_⟩
    · intro σ hs
      obtain ⟨τ, ht, h⟩ := af σ hs
      obtain ⟨υ, hu, k⟩ := bg τ ht
      exact ⟨υ, hu, fun m => by simp only [product, mul_vec, k, h]⟩
    · intro υ hu
      obtain ⟨τ, ht, k⟩ := bh υ hu
      obtain ⟨σ, hs, h⟩ := ag τ ht
      exact ⟨σ, hs, fun m => by simp only [product, mul_vec, k, h]⟩

private def shearInv : IntMat 2 :=
  fun i j => if i.val = 0 then (if j.val = 0 then 1 else -1) else if j.val = 1 then 1 else 0

private def shear : GLnZ 2 where
  mat := shearMat2
  inv := shearInv
  mul_inv := by
    funext i j
    exact (by decide : ∀ i j, matMul shearMat2 shearInv i j = idMat 2 i j) i j
  inv_mul := by
    funext i j
    exact (by decide : ∀ i j, matMul shearInv shearMat2 i j = idMat 2 i j) i j

private lemma sheared : FanEquivGL 2 fanP2 fanP2Sheared := by
  change FanEquivGL 2 fanP2 (fanP2.map (mapCone shear))
  refine ⟨shear, ?_, ?_⟩
  · intro σ hs
    exact ⟨mapCone shear σ, List.mem_map.mpr ⟨σ, hs, rfl⟩, fun _ => Iff.rfl⟩
  · intro τ ht
    obtain ⟨σ, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨σ, hs, fun _ => Iff.rfl⟩

private def test (σ : RationalCone 2) (m : LatticeVec 2) : Bool :=
  σ.rays.all fun v => decide (0 ≤ pairing 2 m v)

private def signs (σ : RationalCone 2) : Bool × Bool :=
  (test σ (vec2 1 0), test σ (vec2 0 1))

private lemma signs_eq {σ τ : RationalCone 2} (h : SameCone 2 σ τ) : signs σ = signs τ := by
  have he (m : LatticeVec 2) : test σ m = test τ m := by
    apply Bool.eq_iff_iff.mpr
    simpa [test, List.all_eq_true, InDualMonoid] using h m
  unfold signs
  rw [he, he]

private lemma distinct : ¬ FanEquivGL 2 fanP2 fanP1xP1 := by
  rintro ⟨A, _, cover⟩
  let L := fanP2.map (fun σ => signs (mapCone A σ))
  have sub : (fanP1xP1.map signs).toFinset ⊆ L.toFinset := by
    intro x hx
    obtain ⟨τ, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨σ, hs, h⟩ := cover τ ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨σ, hs, signs_eq h⟩)
  have hc : (fanP1xP1.map signs).toFinset.card = 4 := by decide
  have hl : L.length = 3 := by rw [List.length_map]; rfl
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
  omega

end OMA.ToricProof

open OMA.ToricProof in
theorem OMA.solution : type_of% @OMA.S_mo_259352.main :=
  ⟨dual, cusp, duality, equivalence,
   ⟨sheared, (duality _ _ _).mpr sheared⟩,
   ⟨distinct, fun h => distinct ((duality _ _ _).mp h)⟩⟩
