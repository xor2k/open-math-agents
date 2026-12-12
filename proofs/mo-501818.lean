import OMAStatements.S_mo_501818
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Equiv.Opposite

open OMA.S_mo_501818
open scoped BigOperators

namespace OMA.Mo501818

private theorem twist {A : Type*} [Ring A] (α β : A ≃+* A) :
    twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have hf (a : A) : f a = a * f 1 := by simpa using hl a 1
    have hv : f.symm 1 * f 1 = 1 := (hf _).symm.trans (f.apply_symm_apply 1)
    have hw : f 1 * f.symm 1 = 1 := by
      apply f.injective
      rw [hf (f 1 * f.symm 1), mul_assoc, hv, mul_one]
    let u : Aˣ := ⟨f 1, f.symm 1, hw, hv⟩
    refine ⟨u, fun a => ?_⟩
    have h := hr 1 (α.symm a)
    rw [one_mul, hf (α (α.symm a)), α.apply_symm_apply] at h
    change β (α.symm a) = (f.symm 1) * a * f 1
    rw [mul_assoc, h, ← mul_assoc, hv, one_mul]
  · rintro ⟨u, hu⟩
    have h (b : A) : β b = (↑(u⁻¹) : A) * α b * ↑u := by
      simpa using hu (α b)
    refine ⟨AddAut.mulRight u, fun a x => mul_assoc a x (u : A), fun x b => ?_⟩
    change (x * α b) * (u : A) = (x * (u : A)) * β b
    rw [h]
    simp only [mul_assoc, ← mul_assoc (u : A), Units.mul_inv, one_mul]

private theorem innerRefl {A : Type*} [Ring A] : isInnerAut (RingEquiv.refl A) :=
  ⟨1, by simp⟩

private theorem innerTrans {A : Type*} [Ring A] (α β : A ≃+* A)
    (ha : isInnerAut α) (hb : isInnerAut β) : isInnerAut (α.trans β) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u * v, fun a => ?_⟩
  change β (α a) = _
  rw [hv, hu]
  simp [mul_assoc]

private theorem innerSymm {A : Type*} [Ring A] (α : A ≃+* A)
    (ha : isInnerAut α) : isInnerAut α.symm := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u⁻¹, fun a => ?_⟩
  have h := hu (α.symm a)
  rw [α.apply_symm_apply] at h
  calc
    α.symm a = ((u : A) * (↑(u⁻¹) * α.symm a * ↑u)) * ↑(u⁻¹) := by
      rw [← mul_assoc (u : A), ← mul_assoc (u : A), Units.mul_inv, one_mul,
        mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [← h, inv_inv]

private theorem innerConj {A : Type*} [Ring A] (α γ : A ≃+* A)
    (hg : isInnerAut γ) : isInnerAut ((α.symm.trans γ).trans α) := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨Units.map α.toMonoidHom u, fun a => ?_⟩
  change α (γ (α.symm a)) = _
  rw [hu, map_mul, map_mul, α.apply_symm_apply]
  rfl

private abbrev Mat (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

private theorem matrixCenter {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (A : Mat R n) :
    (∀ B : Mat R n, A * B = B * A) ↔ ∃! c : R, A = c • (1 : Mat R n) := by
  let k : Fin n := ⟨0, hn⟩
  constructor
  · intro h
    have diag (i j : Fin n) : A i i = A j j := by
      have hh := congrArg (fun B : Mat R n => B i j) (h (Matrix.single i j 1))
      simpa only [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
        mul_one, one_mul] using hh
    have off (i j : Fin n) (hij : i ≠ j) : A i j = 0 := by
      have hh := congrArg (fun B : Mat R n => B i j) (h (Matrix.single j j 1))
      rw [Matrix.mul_single_apply_same, mul_one,
        Matrix.single_mul_apply_of_ne (1 : R) j j i j hij A] at hh
      exact hh
    refine ⟨A k k, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst j
        simpa using diag i k
      · simp [Matrix.one_apply_ne hij, off i j hij]
    · intro c hc
      simpa using (congrArg (fun B : Mat R n => B k k) hc).symm
  · rintro ⟨c, rfl, _⟩ B
    simp

private theorem singleProduct {R : Type*} [CommRing R] {n : ℕ}
    (i j k l : Fin n) (a b : R) :
    (Matrix.single i j a : Mat R n) * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext s t
  by_cases hj : j = k <;> by_cases hs : i = s <;> by_cases ht : l = t <;>
    simp [Matrix.mul_apply, Matrix.single_apply, hj, hs, ht]

private theorem singleScalar {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (r : R) :
    (Matrix.single i j (1 : R) : Mat R n) * (r • (1 : Mat R n)) = Matrix.single i j r := by
  simp [Matrix.smul_single]

private theorem diagonalSum {R : Type*} [CommRing R] (n : ℕ) :
    (∑ i : Fin n, Matrix.single i i (1 : R)) = (1 : Mat R n) := by
  ext i j
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.single, h]
  · intro b _ hb
    simp [Matrix.single, hb]
  · simp


private theorem mulSingleSum {R : Type*} [CommRing R] {n : ℕ}
    (A : Mat R n) (k j : Fin n) :
    A * Matrix.single k j (1 : R) =
      ∑ i : Fin n, Matrix.single i j (A i k) := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.single_apply]
  by_cases h : l = j
  · subst l
    rw [Matrix.mul_single_apply_same]
    simp
  · rw [Matrix.mul_single_apply_of_ne (1 : R) k j i l h A]
    simp [Ne.symm h]

private theorem singleMulSum {R : Type*} [CommRing R] {n : ℕ}
    (A : Mat R n) (i k : Fin n) :
    Matrix.single i k (1 : R) * A =
      ∑ j : Fin n, Matrix.single i j (A k j) := by
  ext l j
  simp only [Matrix.sum_apply, Matrix.single_apply]
  by_cases h : l = i
  · subst l
    rw [Matrix.single_mul_apply_same]
    simp
  · rw [Matrix.single_mul_apply_of_ne (1 : R) i k l j h A]
    simp [Ne.symm h]

private theorem opSum {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Mat R n) :
    MulOpposite.op (∑ i, f i) = ∑ i, MulOpposite.op (f i) :=
  map_sum MulOpposite.opAddEquiv f Finset.univ

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
  [Module (Mat R n) M] [Module (Mat R n)ᵐᵒᵖ M]
  [SMulCommClass (Mat R n) (Mat R n)ᵐᵒᵖ M]

private theorem extractCentral
    (hc : ∀ (c : R) (m : M),
      (c • (1 : Mat R n)) • m = MulOpposite.op (c • (1 : Mat R n)) • m)
    (x : M) (i j : Fin n) (A : Mat R n) :
    A • moritaExtract (R := R) x i j =
      MulOpposite.op A • moritaExtract (R := R) x i j := by
  have hs (a b : Fin n) (r : R) :
      (Matrix.single a b r : Mat R n) • moritaExtract (R := R) x i j =
        MulOpposite.op (Matrix.single a b r) • moritaExtract (R := R) x i j := by
    calc
      _ = (Matrix.single a i r : Mat R n) •
          (MulOpposite.op (Matrix.single j b (1 : R)) • x) := by
        simp only [moritaExtract, Finset.smul_sum, ← mul_smul, singleProduct,
          mul_one, ite_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      _ = (Matrix.single a i (1 : R) : Mat R n) •
          (MulOpposite.op (Matrix.single j b r) • x) := by
        rw [← singleScalar a i r, mul_smul, hc, ← mul_smul, ← MulOpposite.op_mul,
          singleScalar]
      _ = _ := by
        symm
        simp_rw [moritaExtract, Finset.smul_sum,
          ← smul_comm (Matrix.single _ _ (1 : R) : Mat R n),
          ← mul_smul, ← MulOpposite.op_mul, singleProduct, one_mul]
        simp only [apply_ite MulOpposite.op, MulOpposite.op_zero, ite_smul,
          smul_ite, zero_smul, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [Finset.sum_smul, opSum, hs]

omit [SMulCommClass (Mat R n) (Mat R n)ᵐᵒᵖ M] in
private theorem buildExtract (x : M) :
    moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (Matrix.single i i (1 : R) : Mat R n) •
          (MulOpposite.op (Matrix.single j j (1 : R)) • x) := by
      simp only [moritaBuild, moritaExtract, Finset.smul_sum, ← mul_smul,
        singleProduct, mul_one, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    _ = x := by
      simp only [← Finset.smul_sum, ← Finset.sum_smul, ← opSum,
        diagonalSum, MulOpposite.op_one, one_smul]

private theorem extractBuild (Y : Matrix (Fin n) (Fin n) M)
    (hy : ∀ i j (A : Mat R n), A • Y i j = MulOpposite.op A • Y i j) :
    moritaExtract (R := R) (moritaBuild (R := R) Y) = Y := by
  ext i j
  calc
    _ = ∑ k : Fin n, ∑ b : Fin n, (Matrix.single k b (1 : R) : Mat R n) •
          (MulOpposite.op (Matrix.single j k (1 : R)) • Y i b) := by
      simp only [moritaBuild, moritaExtract, Finset.smul_sum,
        ← smul_comm (Matrix.single _ _ (1 : R) : Mat R n), ← mul_smul,
        singleProduct, mul_one, ite_smul, zero_smul]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    _ = ∑ k : Fin n, (Matrix.single k k (1 : R) : Mat R n) • Y i j := by
      simp only [← hy, ← mul_smul, singleProduct, mul_one,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = _ := by rw [← Finset.sum_smul, diagonalSum, one_smul]

omit [Module (Mat R n)ᵐᵒᵖ M] [SMulCommClass (Mat R n) (Mat R n)ᵐᵒᵖ M] in
private theorem buildLeft (Y : Matrix (Fin n) (Fin n) M) (A : Mat R n) :
    A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k : Fin n, (A i k • (1 : Mat R n)) • Y k j) := by
  calc
    _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          (Matrix.single i j (A i k) : Mat R n) • Y k j := by
      simp only [moritaBuild, Finset.smul_sum, ← mul_smul, mulSingleSum, Finset.sum_smul]
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (Matrix.single i j (A i k) : Mat R n) • Y k j := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (Matrix.single i j (A i k) : Mat R n) • Y k j := Finset.sum_comm
    _ = _ := by
      simp only [moritaBuild, Finset.smul_sum, ← mul_smul, singleScalar]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem buildRight (Y : Matrix (Fin n) (Fin n) M)
    (hy : ∀ i j (A : Mat R n), A • Y i j = MulOpposite.op A • Y i j) (A : Mat R n) :
    MulOpposite.op A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k : Fin n, (A k j • (1 : Mat R n)) • Y i k) := by
  calc
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (Matrix.single i j (A k j) : Mat R n) • Y i k := by
      simp only [moritaBuild, Finset.smul_sum,
        ← smul_comm (Matrix.single _ _ (1 : R) : Mat R n), ← hy,
        ← mul_smul, singleMulSum, Finset.sum_smul]
    _ = _ := by
      simp only [moritaBuild, Finset.smul_sum, ← mul_smul, singleScalar]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

end

end OMA.Mo501818

open OMA.Mo501818 in
theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨?_, fun n hn A => matrixCenter n hn A, ?_⟩
  · intro A _
    refine ⟨twist, ?_, ⟨innerRefl, innerTrans, innerSymm, innerConj⟩, ?_, ?_⟩
    · intro α
      have h : (RingEquiv.refl A).symm.trans α = α := by
        ext a
        rfl
      simpa only [h] using twist (RingEquiv.refl A) α
    · intro α z hz a
      simpa only [map_mul, α.apply_symm_apply] using congrArg α (hz (α.symm a))
    · rintro γ ⟨u, hu⟩ z hz
      rw [hu, mul_assoc, hz (u : A), ← mul_assoc, Units.inv_mul, one_mul]
  · intro R M _ _ n _ _ _ hc
    exact ⟨extractCentral hc, buildExtract, fun Y hy =>
      ⟨extractBuild Y hy, buildLeft Y, buildRight Y hy⟩⟩
