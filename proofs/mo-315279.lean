import OMAStatements.S_mo_315279

namespace OMA.Mo315279Helpers

open OMA.S_mo_315279

private lemma prod_zpow_eq {G : Type*} [CommGroup G] {ι : Type*}
    (s : Finset ι) (x : G) (f : ι → ℤ) :
    (∏ i ∈ s, x ^ (f i)) = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]

private lemma negOneUnit_sq (R : Type*) [CommRing R] :
    negOneUnit R * negOneUnit R = 1 := by
  ext
  simp [negOneUnit]

private lemma negOneUnit_zpow_sq (R : Type*) [CommRing R] (k : ℤ) :
    (negOneUnit R ^ k) ^ (2 : ℕ) = 1 := by
  rw [sq, ← mul_zpow, negOneUnit_sq, one_zpow]

private lemma pairing_mul (R : Type*) [CommRing R] (n : ℕ) (z1 z2 : Fin n → Rˣ)
    (b1 b2 : Fin n → ℤ) :
    residuePairing (fun i => z1 i * z2 i) b1 = residuePairing z1 b1 * residuePairing z2 b1 ∧
    residuePairing z1 (fun i => b1 i + b2 i) = residuePairing z1 b1 * residuePairing z1 b2 := by
  exact ⟨by simp [residuePairing, mul_zpow, Finset.prod_mul_distrib],
    by simp [residuePairing, zpow_add, Finset.prod_mul_distrib]⟩

private lemma pairing_scale (R : Type*) [CommRing R] (n : ℕ) (alpha : Rˣ) (z : Fin n → Rˣ)
    (b : Fin n → ℤ) (hb : Finset.sum Finset.univ b = 0) :
    residuePairing (fun i => alpha * z i) b = residuePairing z b := by
  rw [(pairing_mul R n (fun _ => alpha) z b b).1]
  have h : residuePairing (fun _ => alpha) b = 1 := by
    unfold residuePairing
    rw [prod_zpow_eq, hb, zpow_zero]
  rw [h, one_mul]

private lemma tame_rescale (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → Rˣ)
    (f u : CuspidalData R n) (i : Fin n) :
    tameSymbol (rescaleUniformizers lam f) (rescaleUniformizers lam u) i = tameSymbol f u i := by
  unfold tameSymbol rescaleUniformizers
  dsimp
  have hexp : (-u.ord i) * f.ord i + (-f.ord i) * (-u.ord i) = 0 := by
    simp [mul_comm]
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, mul_mul_mul_comm,
    ← zpow_add, hexp, zpow_zero, mul_one, ← mul_assoc]

private lemma weil_scale (R : Type*) [CommRing R] (n : ℕ) (alpha beta : Rˣ)
    (f u : CuspidalData R n) :
    weilProduct (scaleUnit alpha f) (scaleUnit beta u) = weilProduct f u := by
  unfold weilProduct tameSymbol scaleUnit
  dsimp
  have hterm (i : Fin n) :
      negOneUnit R ^ (f.ord i * u.ord i) * (beta * u.coeff i) ^ (f.ord i) *
        (alpha * f.coeff i) ^ (-u.ord i) =
      (negOneUnit R ^ (f.ord i * u.ord i) * u.coeff i ^ (f.ord i) *
        f.coeff i ^ (-u.ord i)) * (beta ^ (f.ord i) * alpha ^ (-u.ord i)) := by
    rw [mul_zpow, mul_zpow, mul_assoc, mul_mul_mul_comm,
      mul_comm (beta ^ (f.ord i) * alpha ^ (-u.ord i))]
    simp only [mul_assoc]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hb : (∏ i : Fin n, beta ^ (f.ord i)) = 1 := by
    rw [prod_zpow_eq, f.sum_ord_zero, zpow_zero]
  have ha : (∏ i : Fin n, alpha ^ (-u.ord i)) = 1 := by
    rw [prod_zpow_eq, Finset.sum_neg_distrib, u.sum_ord_zero, neg_zero, zpow_zero]
  rw [hb, ha, mul_one, mul_one]

private lemma reciprocity (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) (mVec : Fin n → ℤ)
    (f u : CuspidalData R n) (hf : ∀ i : Fin n, f.ord i = m * mVec i)
    (hw : weilProduct f u = 1) :
    (residuePairing (torusRep f) u.ord)⁻¹ =
      reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u ∧
    ((residuePairing (torusRep f) u.ord)⁻¹) ^ (2 : ℕ) =
      (modularUnitProduct m mVec u) ^ (2 : ℕ) := by
  have hfactor : weilProduct f u =
      reciprocitySign R (fun i => m * mVec i) u.ord *
        modularUnitProduct m mVec u * residuePairing (torusRep f) u.ord := by
    unfold weilProduct tameSymbol reciprocitySign modularUnitProduct residuePairing torusRep
    simp_rw [hf, inv_zpow, zpow_neg, Finset.prod_mul_distrib, prod_zpow_eq]
  rw [hw] at hfactor
  have hinv := inv_eq_of_mul_eq_one_left hfactor.symm
  refine ⟨hinv, ?_⟩
  rw [hinv, mul_pow]
  unfold reciprocitySign
  rw [negOneUnit_zpow_sq, one_mul]

private lemma pairing_rescale (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) (mVec : Fin n → ℤ)
    (lam : Fin n → Rˣ) (f u : CuspidalData R n) (hf : ∀ i : Fin n, f.ord i = m * mVec i) :
    (residuePairing (torusRep (rescaleUniformizers lam f)) (rescaleUniformizers lam u).ord)⁻¹ =
      (residuePairing (torusRep f) u.ord)⁻¹ *
        Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) ∧
    modularUnitProduct m mVec (rescaleUniformizers lam u) =
      modularUnitProduct m mVec u *
        Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) := by
  refine ⟨?_, ?_⟩
  · unfold residuePairing torusRep rescaleUniformizers
    dsimp
    have hterm (i : Fin n) :
        ((f.coeff i * (lam i) ^ (-f.ord i))⁻¹) ^ (u.ord i) =
        ((f.coeff i)⁻¹) ^ (u.ord i) * (lam i) ^ (m * mVec i * u.ord i) := by
      rw [mul_inv, ← zpow_neg, neg_neg, mul_zpow, ← zpow_mul, hf i]
    simp_rw [hterm, Finset.prod_mul_distrib, mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => (zpow_neg _ _).symm)
  · unfold modularUnitProduct rescaleUniformizers
    dsimp
    have hterm (i : Fin n) :
        (u.coeff i * (lam i) ^ (-u.ord i)) ^ (m * mVec i) =
        u.coeff i ^ (m * mVec i) * (lam i) ^ (-(m * mVec i * u.ord i)) := by
      rw [mul_zpow, ← zpow_mul, neg_mul, mul_comm (u.ord i) (m * mVec i)]
    simp_rw [hterm, Finset.prod_mul_distrib]

private lemma pairing_and_product_scale (R : Type*) [CommRing R] (n : ℕ)
    (m : ℤ) (mVec : Fin n → ℤ) (alpha beta : Rˣ) (f u : CuspidalData R n)
    (hm : Finset.sum Finset.univ mVec = 0) :
    residuePairing (torusRep (scaleUnit alpha f)) u.ord = residuePairing (torusRep f) u.ord ∧
    modularUnitProduct m mVec (scaleUnit beta u) = modularUnitProduct m mVec u := by
  refine ⟨?_, ?_⟩
  · have htorus : torusRep (scaleUnit alpha f) = fun i => alpha⁻¹ * torusRep f i := by
      funext i
      unfold torusRep scaleUnit
      dsimp
      rw [mul_inv]
    rw [htorus]
    exact pairing_scale R n alpha⁻¹ (torusRep f) u.ord u.sum_ord_zero
  · unfold modularUnitProduct scaleUnit
    dsimp
    simp_rw [mul_zpow, Finset.prod_mul_distrib]
    have hbeta : (∏ i : Fin n, beta ^ (m * mVec i)) = 1 := by
      rw [prod_zpow_eq, ← Finset.mul_sum, hm, mul_zero, zpow_zero]
    rw [hbeta, one_mul]

end OMA.Mo315279Helpers

open OMA.Mo315279Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_315279.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n z1 z2 b1 b2
    exact pairing_mul R n z1 z2 b1 b2
  · intro R _ n alpha z b hb
    exact pairing_scale R n alpha z b hb
  · intro R _ n lam f u i
    exact tame_rescale R n lam f u i
  · intro R _ n alpha beta f u
    exact weil_scale R n alpha beta f u
  · intro R _ n m mVec f u hf hw
    exact reciprocity R n m mVec f u hf hw
  · intro R _ n m mVec lam f u hf
    exact pairing_rescale R n m mVec lam f u hf
  · intro R _ n m mVec alpha beta f u hm
    exact pairing_and_product_scale R n m mVec alpha beta f u hm
  · intro R _ n f u1 u2
    exact (pairing_mul R n (OMA.S_mo_315279.torusRep f) (OMA.S_mo_315279.torusRep f)
      u1.ord u2.ord).2
