import OMAStatements.S_mo_173009

open scoped BigOperators Kronecker

namespace OMA.Mo173009Proof

open OMA.S_mo_173009

private theorem shiftedSign (m : ℕ) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) =
      (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) := by
  have hi : m + 1 + (Fin.rev i : ℕ) = (i : ℕ) + 1 + 2 * (Fin.rev i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  rw [← pow_add, hi, pow_add, pow_mul, pow_succ (-1 : ℤ) (i : ℕ)]
  norm_num

private theorem reversedSign {m : ℕ} (hm : m % 2 = 1) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ (Fin.rev i : ℕ) = -((-1 : ℤ) ^ (i : ℕ)) := by
  have he : m + 1 = 2 * ((m + 1) / 2) := by omega
  have hp : (-1 : ℤ) ^ (m + 1) = 1 := by rw [he, pow_mul]; norm_num
  simpa [hp] using (shiftedSign m i).symm

private theorem eulerZero (m : ℕ) (c : Fin (m + 1) → ℕ) (hm : m % 2 = 1)
    (hc : ∀ i, c (Fin.rev i) = c i) : complexEulerChar c = 0 := by
  unfold complexEulerChar
  have h := Fin.rev_bijective.sum_comp (fun i : Fin (m + 1) => (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ))
  simp only [reversedSign hm, hc, neg_mul, Finset.sum_neg_distrib] at h
  omega

private theorem factor {K : Type} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i, Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByLocalSystem D M) =
      (complexDet D) ^ r * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
  unfold twistedComplexDet complexDet
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (D i ⊗ₖ M i).det ^ ((-1 : ℤ) ^ (i : ℕ)) = _
  rw [Matrix.det_kronecker]
  simp only [Fintype.card_fin, mul_zpow]
  congr 1
  · rw [← zpow_natCast (D i).det r, ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast]
  · rw [zpow_mul', zpow_natCast]

private theorem factorLine {K : Type} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i, Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByDetBundle D M) =
      complexDet D * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
  let N (i : Fin (m + 1)) : Matrix (Fin 1) (Fin 1) K := fun _ _ => (M i).det
  change twistedComplexDet (twistByLocalSystem D N) = _
  have hN (i : Fin (m + 1)) : (N i).det = (M i).det := Matrix.det_fin_one (N i)
  simpa only [hN, pow_one] using factor D N

private theorem prodOfZpow {K : Type} [Field K] {ι : Type} (x : K) (hx : x ≠ 0)
    (s : Finset ι) (f : ι → ℤ) : (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

private theorem symmetricProduct {K : Type} [Field K] {m : ℕ} (hm : m % 2 = 1)
    (f : Fin (m + 1) → K) (hf : ∀ i, f i ≠ 0) (hs : ∀ i, f (Fin.rev i) = f i) :
    (∏ i : Fin (m + 1), f i ^ ((-1 : ℤ) ^ (i : ℕ))) ^ 2 = 1 := by
  let g (i : Fin (m + 1)) : K := f i ^ ((-1 : ℤ) ^ (i : ℕ))
  have hg (i : Fin (m + 1)) : g (Fin.rev i) = (g i)⁻¹ := by
    simp only [g, hs, reversedSign hm, zpow_neg]
  have h := Fin.rev_bijective.prod_comp g
  simp only [hg, Finset.prod_inv_distrib] at h
  have hn : (∏ i, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf i)
  change (∏ i, g i) ^ 2 = 1
  rw [pow_two]
  calc
    (∏ i, g i) * (∏ i, g i) = (∏ i, g i)⁻¹ * (∏ i, g i) :=
      congrArg (fun x => x * (∏ i, g i)) h.symm
    _ = 1 := inv_mul_cancel₀ hn

private theorem signedProduct {K : Type} [Field K] {m : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i, Matrix (Fin (c i)) (Fin (c i)) K) (hm : m % 2 = 1)
    (hD : ∀ i, (D i).det ≠ 0)
    (hs : ∀ i, (D (Fin.rev i)).det ^ 2 = (D i).det ^ 2) :
    (complexDet D) ^ 4 = 1 := by
  have hp : (complexDet D) ^ 2 =
      ∏ i : Fin (m + 1), ((D i).det ^ 2) ^ ((-1 : ℤ) ^ (i : ℕ)) := by
    unfold complexDet
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast _ 2, ← zpow_natCast (D i).det 2, zpow_comm]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hp]
  exact symmetricProduct hm _ (fun i => pow_ne_zero _ (hD i)) hs

end OMA.Mo173009Proof

open OMA.S_mo_173009 OMA.Mo173009Proof

theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  refine ⟨?_, ?_, ?_, shiftedSign, eulerZero, ?_, ?_⟩
  · intro K _ m c
    refine ⟨by simp [complexDet], ?_, ?_⟩
    · intro A B
      simp only [complexDet, Matrix.det_mul, mul_zpow, Finset.prod_mul_distrib]
    · intro D
      simp only [complexDet, Matrix.det_transpose]
  · intro K _ m r c D M
    refine ⟨factor D M, fun hr => ?_⟩
    rw [factor D M, factorLine D M, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hr]
  · intro K _ m r c D M₀ hM
    rw [factor D (fun _ => M₀), complexEulerChar, prodOfZpow _ hM]
  · intro K _ m c D hm hD hs
    exact symmetricProduct hm (fun i => (D i).det) hD hs
  · intro K _ m c D hm hD hs
    exact signedProduct D hm hD hs
