import OMAStatements.S_mo_259006

open OMA.S_mo_259006
open Polynomial
open scoped BigOperators

lemma mo259006_rigid {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a : G → ℂ) (A : Matrix G G ℂ) (hS : IsUnit (groupMat a).det)
    (hA : A * groupMat a = groupMat a * Matrix.diagonal a)
    (ha : Function.Injective a) (hs : (∑ k, a k) ≠ 0)
    (i : G) (v : G → ℂ) (hv : A.mulVec v = a i • v)
    (hsum : ∑ k, v k = ∑ k, a k) :
    ∀ k, v k = a (i⁻¹ * k) := by
  let S := groupMat a
  let w := S⁻¹.mulVec v
  have hw : S.mulVec w = v := by
    change S.mulVec (S⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS, Matrix.one_mulVec]
  have hw' : S.mulVec ((Matrix.diagonal a).mulVec w) = S.mulVec (a i • w) := by
    rw [Matrix.mulVec_mulVec, ← hA, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_smul, hw, hv]
  have he : (Matrix.diagonal a).mulVec w = a i • w := by
    have := congrArg (fun x => S⁻¹.mulVec x) hw'
    simpa only [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.nonsing_inv_mul S hS, one_mul, Matrix.one_mulVec] using this
  have hz (j : G) (hj : j ≠ i) : w j = 0 := by
    have ej := congrFun he j
    rw [Matrix.mulVec_diagonal] at ej
    change a j * w j = a i * w j at ej
    exact (mul_eq_zero.mp (show (a j - a i) * w j = 0 by rw [sub_mul, ej, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hj (ha h)))
  have hcol (k : G) : v k = a (i⁻¹ * k) * w i := by
    rw [← hw]
    change (∑ j, S k j * w j) = _
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      simp [hz j hj]
    · simp
  have hsum' : (∑ k, a k) * w i = ∑ k, a k := by
    rw [← Equiv.sum_comp (Equiv.mulLeft i⁻¹) a, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun k _ => (hcol k).symm).trans
      (hsum.trans (Equiv.sum_comp (Equiv.mulLeft i⁻¹) a).symm)
  have hi : w i = 1 := mul_left_cancel₀ hs (by simpa using hsum')
  intro k
  rw [hcol, hi, mul_one]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_259006.main := by
  intro G _ _ _ a hd B hB hirr
  classical
  let S := groupMat a
  let A := B.map (algebraMap ℚ ℂ)
  let p := B.charpoly
  have hU : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  change A = S * Matrix.diagonal a * S⁻¹ at hB
  have hAS : A * S = S * Matrix.diagonal a := by
    rw [hB, mul_assoc, Matrix.nonsing_inv_mul S hU, mul_one]
  have hp : p.map (algebraMap ℚ ℂ) = ∏ i, (X - C (a i)) := by
    rw [← Matrix.charpoly_map, ← show A = B.map (algebraMap ℚ ℂ) from rfl,
      hB, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul S hU,
      one_mul, Matrix.charpoly_diagonal]
  have ha : Function.Injective a := by
    have hn := Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap ℚ ℂ)).mpr hirr.separable)
    change ((p.map (algebraMap ℚ ℂ)).roots).Nodup at hn
    have hne : p.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
    rw [hp, Polynomial.roots_prod _ _ (hp ▸ hne)] at hn
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hn
    intro i j hij
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hn i
      (by simp) j (by simp) hij
  have htr : algebraMap ℚ ℂ B.trace = ∑ k, a k := by
    calc
      algebraMap ℚ ℂ B.trace = A.trace := by
        simp [Matrix.trace, A, Matrix.map_apply]
      _ = ∑ k, a k := by
        rw [hB, Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul S hU,
          one_mul, Matrix.trace_diagonal]
  have hs : (∑ k, a k) ≠ 0 := by
    intro hzero
    have hv : S.mulVec (1 : G → ℂ) = 0 := by
      funext k
      change (∑ i, a (i⁻¹ * k) * 1) = 0
      simpa only [mul_one, hzero] using
        (Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight k))
          (fun i => a (i⁻¹ * k)) a (fun i => rfl))
    have hz := congrArg (fun x => S⁻¹.mulVec x) hv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hU, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hz
    exact one_ne_zero (congrFun hz (1 : G))
  have hroot (z : ℂ) : z ∈ p.rootSet ℂ ↔ ∃ i, a i = z := by
    rw [Polynomial.mem_rootSet, Polynomial.aeval_def, ← Polynomial.eval_map, hp,
      Polynomial.eval_prod]
    have hn : p ≠ 0 := hirr.ne_zero
    rw [and_iff_right hn]
    simp only [eval_sub, eval_X, eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  have : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  let R := Polynomial.Gal.rootsEquivRoots p ℂ
  let e : p.SplittingField →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift p (IsAlgClosed.splits _)
  let r (i : G) : p.rootSet ℂ := ⟨a i, (hroot (a i)).mpr ⟨i, rfl⟩⟩
  let b (i : G) : p.SplittingField := (R.symm (r i)).val
  have he (x : p.rootSet p.SplittingField) : (R x).val = e x.val := by
    rfl
  have heb (i : G) : e (b i) = a i := by
    rw [← show (R (R.symm (r i))).val = e (b i) from he _,
      Equiv.apply_symm_apply]
  have hσ (σ : p.Gal) (i : G) : (σ • r i).val = e (σ (b i)) := by
    rw [Polynomial.Gal.smul_def]
    exact he _
  have hb : Function.Injective b := by
    intro i j hij
    apply ha
    simpa only [heb] using congrArg e hij
  have hfix (σ : p.Gal) (q : ℚ) :
      σ (algebraMap ℚ p.SplittingField q) = algebraMap ℚ p.SplittingField q :=
    AlgEquiv.commutes σ q
  have hsum : ∑ k, b k = algebraMap ℚ p.SplittingField B.trace := by
    apply e.injective
    change e (∑ k, b k) = e (algebraMap ℚ p.SplittingField B.trace)
    simp only [map_sum, heb, AlgHom.commutes, htr]
  have hev (k : G) : (∑ j, (algebraMap ℚ p.SplittingField (B k j)) * b j) = b 1 * b k := by
    apply e.injective
    change e (∑ j, (algebraMap ℚ p.SplittingField (B k j)) * b j) = e (b 1 * b k)
    simp only [map_sum, map_mul, AlgHom.commutes, heb]
    have hk := congrArg (fun M : Matrix G G ℂ => M k (1 : G)) hAS
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hk
    simpa only [S, A, groupMat, Matrix.of_apply, Matrix.map_apply, inv_one,
      one_mul, mul_comm (a k)] using hk
  have hshift (σ : p.Gal) : ∃ t : G, ∀ k, σ (b k) = b (t * k) := by
    obtain ⟨i, hi⟩ := (hroot _).mp (σ • r 1).property
    rw [hσ] at hi
    let v (k : G) := e (σ (b k))
    have hv : A.mulVec v = a i • v := by
      funext k
      have hk := congrArg (fun x : p.SplittingField => e (σ x)) (hev k)
      change (∑ j, (algebraMap ℚ ℂ (B k j)) * v j) = a i * v k
      simpa only [map_sum, map_mul, hfix, AlgHom.commutes, ← hi, v] using hk
    have hsv : ∑ k, v k = ∑ k, a k := by
      have hh := congrArg (fun x : p.SplittingField => e (σ x)) hsum
      simpa only [map_sum, hfix, AlgHom.commutes, htr, v] using hh
    refine ⟨i⁻¹, fun k => e.injective ?_⟩
    change v k = e (b (i⁻¹ * k))
    rw [heb]
    exact mo259006_rigid a A hU hAS ha hs i v hv hsv k
  choose t ht using hshift
  let f : p.Gal →* G :=
    { toFun := t
      map_one' := by
        have h := ht 1 1
        change b 1 = b (t 1 * 1) at h
        apply hb
        simpa only [mul_one] using h.symm
      map_mul' := by
        intro σ τ
        apply hb
        calc
          b (t (σ * τ)) = (σ * τ) (b 1) := by simpa using (ht (σ * τ) 1).symm
          _ = σ (τ (b 1)) := rfl
          _ = b (t σ * t τ) := by rw [ht, mul_one, ht] }
  have hf : Function.Injective f := by
    intro σ τ h
    apply DFunLike.ext
    have hh : σ.toAlgHom = τ.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top (Polynomial.SplittingField.adjoin_rootSet p)
      intro x hx
      obtain ⟨i, hi⟩ := (hroot (R ⟨x, hx⟩).val).mp (R ⟨x, hx⟩).property
      have hxi : x = b i := by
        apply e.injective
        change e x = e (b i)
        exact (he ⟨x, hx⟩).symm.trans (hi.symm.trans (heb i).symm)
      change σ x = τ x
      change t σ = t τ at h
      rw [hxi, ht, ht, h]
    intro x
    exact DFunLike.congr_fun hh x
  have hf' : Function.Surjective f := by
    intro g
    have := Polynomial.Gal.galAction_isPretransitive p ℂ hirr
    obtain ⟨σ, hσr⟩ := MulAction.exists_smul_eq p.Gal (r 1) (r g)
    refine ⟨σ, ha ?_⟩
    have h := congrArg Subtype.val hσr
    rw [hσ, ht, mul_one, heb] at h
    exact h
  exact ⟨MulEquiv.ofBijective f ⟨hf, hf'⟩⟩
