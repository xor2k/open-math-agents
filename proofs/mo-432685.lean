import OMAStatements.S_mo_432685
import Mathlib

open OMA.S_mo_432685

namespace OMAMo432685Proof

private lemma eisenbud_ker_eq_range {R : Type} [CommRing R] (f : R)
    (hf : ∀ x : R, f * x = 0 → x = 0) {r : ℕ}
    (φ ψ : Matrix (Fin r) (Fin r) R)
    (h1 : φ * ψ = f • (1 : Matrix (Fin r) (Fin r) R))
    (h2 : ψ * φ = f • (1 : Matrix (Fin r) (Fin r) R)) :
    LinearMap.ker (modMap f φ) = LinearMap.range (modMap f ψ) := by
  let I : Ideal R := Ideal.span ({f} : Set R)
  let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  ext v
  constructor
  · intro hv
    have hrep : ∀ i : Fin r, ∃ a : R, q a = v i := fun i => Ideal.Quotient.mk_surjective (v i)
    let a : Fin r → R := fun i => Classical.choose (hrep i)
    have ha : ∀ i, q (a i) = v i := fun i => Classical.choose_spec (hrep i)
    have hmem : ∀ i : Fin r, (φ.mulVec a) i ∈ I := fun i => by
      have hi : (modMap f φ v) i = 0 := congr_fun hv i
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← hi]
      change q (∑ j, φ i j * a j) = ∑ j, q (φ i j) * v j
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ha j]
    have hw_ex : ∀ i : Fin r, ∃ b : R, (φ.mulVec a) i = f * b := fun i => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hmem i)
      exact ⟨b, hb⟩
    let b : Fin r → R := fun i => Classical.choose (hw_ex i)
    have hb : φ.mulVec a = f • b := funext fun i => Classical.choose_spec (hw_ex i)
    have hmul : ψ.mulVec (φ.mulVec a) = ψ.mulVec (f • b) := congr_arg ψ.mulVec hb
    rw [Matrix.mulVec_mulVec, h2, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    have hveq : a = ψ.mulVec b := funext fun i => by
      have hi := congr_fun hmul i
      have hsub : f * (a i - (ψ.mulVec b) i) = 0 := by
        change f * a i = f * (ψ.mulVec b) i at hi
        rw [mul_sub, hi, sub_self]
      exact sub_eq_zero.mp (hf _ hsub)
    refine ⟨fun i => q (b i), funext fun i => ?_⟩
    rw [← ha i, hveq]
    change ∑ j, q (ψ i j) * q (b j) = q (∑ j, ψ i j * b j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul q _ _).symm
  · rintro ⟨w, rfl⟩
    ext i
    change ((ψ.map q).mulVec w) |> fun _ =>
      ((φ.map q).mulVec ((ψ.map q).mulVec w)) i = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h1]
    change (Matrix.mulVec ((f • (1 : Matrix (Fin r) (Fin r) R)).map q) w) i = 0
    have hzero : (f • (1 : Matrix (Fin r) (Fin r) R)).map q = 0 := by
      ext j l
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.zero_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [ite_true, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
      · simp [hjl]
    rw [hzero, Matrix.zero_mulVec, Pi.zero_apply]

private lemma eisenbud_all {R : Type} [CommRing R] (f : R)
    (hf : ∀ x : R, f * x = 0 → x = 0) (r : ℕ)
    (φ ψ : Matrix (Fin r) (Fin r) R)
    (h1 : φ * ψ = f • (1 : Matrix (Fin r) (Fin r) R))
    (h2 : ψ * φ = f • (1 : Matrix (Fin r) (Fin r) R)) :
    LinearMap.ker (modMap f φ) = LinearMap.range (modMap f ψ) ∧
    LinearMap.ker (modMap f ψ) = LinearMap.range (modMap f φ) ∧
    Nonempty (LinearMap.ker (modMap f φ) ≃ₗ[R ⧸ Ideal.span ({f} : Set R)]
      ((Fin r → R ⧸ Ideal.span ({f} : Set R)) ⧸ LinearMap.range (modMap f φ))) ∧
    Nonempty (LinearMap.ker (modMap f ψ) ≃ₗ[R ⧸ Ideal.span ({f} : Set R)]
      ((Fin r → R ⧸ Ideal.span ({f} : Set R)) ⧸ LinearMap.range (modMap f ψ))) := by
  have hk1 := eisenbud_ker_eq_range f hf φ ψ h1 h2
  have hk2 := eisenbud_ker_eq_range f hf ψ φ h2 h1
  refine ⟨hk1, hk2, ?_, ?_⟩
  · exact ⟨((Submodule.quotEquivOfEq _ _ hk2.symm).trans (modMap f ψ).quotKerEquivRange |>.trans
      (LinearEquiv.ofEq _ _ hk1.symm)).symm⟩
  · exact ⟨((Submodule.quotEquivOfEq _ _ hk1.symm).trans (modMap f φ).quotKerEquivRange |>.trans
      (LinearEquiv.ofEq _ _ hk2.symm)).symm⟩

private lemma truncPoly_equiv {K : Type} [Field K] (n : ℕ) :
    Nonempty (TruncPoly K n ≃ₗ[K] (Fin n → K)) := by
  let I : Ideal (Polynomial K) := Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))
  let toF : TruncPoly K n →ₗ[K] (Fin n → K) :=
    (I.restrictScalars K).liftQ
      { toFun := fun p i => p.coeff i.val
        map_add' := fun p q => funext fun i => Polynomial.coeff_add p q i.val
        map_smul' := fun c p => funext fun i => by simp }
      fun p hp => by
        rw [LinearMap.mem_ker]
        funext i
        change p ∈ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K)) at hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        change (Polynomial.X ^ n * q).coeff i.val = 0
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ n ≤ i.val by omega]
  let fromF : (Fin n → K) →ₗ[K] TruncPoly K n :=
    { toFun := fun v => Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val)
      map_add' := fun u v => by
        rw [← map_add]; congr 1
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change Ideal.Quotient.mk I _ = c • Ideal.Quotient.mk I _
        rw [show c • Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val) =
          Ideal.Quotient.mk I (c • ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val) from rfl]
        congr 1
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul, mul_assoc] }
  refine ⟨LinearEquiv.ofLinearMap toF fromF ?_ ?_⟩
  · apply LinearMap.ext; intro v; funext i
    change (∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val).coeff i.val = v i
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  · apply LinearMap.ext; intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val) =
      Ideal.Quotient.mk I p
    symm
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    have hdvd : Polynomial.X ^ n ∣ (p - ∑ i : Fin n, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      have hs : (∑ i : Fin n, (Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val).coeff d) = p.coeff d := by
        rw [Finset.sum_eq_single ⟨d, hd⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hj
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show d ≠ j.val from fun h => hj (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, sub_self]
    exact hdvd

private lemma truncPoly_all {K : Type} [Field K] (n : ℕ) (hn : 2 ≤ n) :
    (∀ a : TruncPoly K n, (∀ b : TruncPoly K n, truncTrace K n (a * b) = 0) → a = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < n →
      let φ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ k
      let ψ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ (n - k)
      Nonempty (LinearMap.ker (modMap (Polynomial.X ^ n) φ) ≃ₗ[TruncPoly K n]
        ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ))) ∧
      Nonempty (LinearMap.ker (modMap (Polynomial.X ^ n) ψ) ≃ₗ[TruncPoly K n]
        ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ))) ∧
      Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ)) = k ∧
      Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ)) = n - k ∧
      (2 * k ≠ n →
        Module.finrank K (LinearMap.ker (modMap (Polynomial.X ^ n) ψ)) ≠
        Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ)))) := by
  let I : Ideal (Polynomial K) := Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))
  have hXnz : ∀ p : Polynomial K, Polynomial.X ^ n * p = 0 → p = 0 := fun p hp =>
    (mul_eq_zero.mp hp).resolve_left (pow_ne_zero n Polynomial.X_ne_zero)
  constructor
  · intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    have h0 := ha (Ideal.Quotient.mk I (Polynomial.X ^ (n - 1 - d)))
    change (if n = 0 then 0 else (p * Polynomial.X ^ (n - 1 - d)).coeff (n - 1)) = 0 at h0
    rw [if_neg (by omega : n ≠ 0), Polynomial.coeff_mul_X_pow', if_pos (by omega)] at h0
    have heq : n - 1 - (n - 1 - d) = d := by omega
    rwa [heq] at h0
  · intro k hk1 hkn
    let φ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ k
    let ψ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ (n - k)
    have h1 : φ * ψ = (Polynomial.X : Polynomial K) ^ n • (1 : Matrix (Fin 1) (Fin 1) (Polynomial K)) :=
      Matrix.ext fun i j => by
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        simp only [φ, ψ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          ← pow_add, show k + (n - k) = n by omega]
    have h2 : ψ * φ = (Polynomial.X : Polynomial K) ^ n • (1 : Matrix (Fin 1) (Fin 1) (Polynomial K)) :=
      Matrix.ext fun i j => by
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        simp only [φ, ψ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          ← pow_add, show n - k + k = n by omega]
    obtain ⟨hker1, hker2, he1, he2⟩ := eisenbud_all (Polynomial.X ^ n) hXnz 1 φ ψ h1 h2
    have hfin_coker : ∀ m : ℕ, m ≤ n →
        let M : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ m
        Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) M)) = m := by
      intro m hmn M
      let Im : Ideal (Polynomial K) := Ideal.span ({Polynomial.X ^ m} : Set (Polynomial K))
      let f : (Fin 1 → TruncPoly K n) →ₗ[K] TruncPoly K m :=
        { toFun := fun v =>
            Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hmn)) (v 0)
          map_add' := fun u v => map_add _ (u 0) (v 0)
          map_smul' := fun c v => by
            obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v 0)
            rw [Pi.smul_apply, ← hp]; rfl }
      have hf_surj : Function.Surjective f := fun y => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨fun _ => Ideal.Quotient.mk I p, rfl⟩
      let hle : I ≤ Im := Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hmn)
      have hf_ker : LinearMap.ker f = (LinearMap.range (modMap (Polynomial.X ^ n) M)).restrictScalars K := by
        ext v; constructor
        · intro hv
          obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v 0)
          change Ideal.Quotient.factor hle (v 0) = 0 at hv
          rw [← hp] at hv
          change Ideal.Quotient.mk Im p = 0 at hv
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hv
          rcases hv with ⟨q, rfl⟩
          refine ⟨fun _ => Ideal.Quotient.mk I q, funext fun i => ?_⟩
          fin_cases i
          change (modMap (Polynomial.X ^ n) M (fun _ => Ideal.Quotient.mk I q)) 0 = v 0
          simp only [modMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, M, I]
          change Ideal.Quotient.mk I (Polynomial.X ^ m) * Ideal.Quotient.mk I q = v 0
          rw [← map_mul, hp]
        · rintro ⟨w, rfl⟩
          rw [LinearMap.mem_ker]
          obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (w 0)
          have hmw : (modMap (Polynomial.X ^ n) M w) 0 = Ideal.Quotient.mk I (Polynomial.X ^ m) * w 0 := by
            simp only [modMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, M, I]
            rfl
          change Ideal.Quotient.factor hle ((modMap (Polynomial.X ^ n) M w) 0) = 0
          rw [hmw, ← hq, ← map_mul]
          change Ideal.Quotient.mk Im (Polynomial.X ^ m * q) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
      have heq_q : ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) M)) ≃ₗ[K] TruncPoly K m :=
        (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans (f.quotKerEquivOfSurjective hf_surj)
      obtain ⟨eK⟩ := truncPoly_equiv (K := K) m
      rw [LinearEquiv.finrank_eq (heq_q.trans eK), Module.finrank_pi_fintype]
      simp
    have hfk : Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ)) = k :=
      hfin_coker k (le_of_lt hkn)
    have hfnk : Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ)) = n - k :=
      hfin_coker (n - k) (Nat.sub_le n k)
    refine ⟨he1, he2, hfk, hfnk, fun hne => ?_⟩
    obtain ⟨e2⟩ := he2
    have he2K : LinearMap.ker (modMap (Polynomial.X ^ n) ψ) ≃ₗ[K]
        ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ)) :=
      e2.restrictScalars K
    rw [LinearEquiv.finrank_eq he2K, hfnk, hfk]
    omega

private lemma dualProd_equiv {K : Type} [Field K] :
    Nonempty (DualProd K ≃ₗ[K] (Fin 4 → K)) := by
  let I : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))
  let e0 : Fin 2 →₀ ℕ := 0
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e2 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let e3 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let exps : Fin 4 → (Fin 2 →₀ ℕ) := ![e0, e1, e2, e3]
  let toF : DualProd K →ₗ[K] (Fin 4 → K) :=
    (I.restrictScalars K).liftQ
      { toFun := fun p i => MvPolynomial.coeff (exps i) p
        map_add' := fun p q => funext fun i => by simp
        map_smul' := fun c p => funext fun i => by simp }
      fun p hp => by
        rw [LinearMap.mem_ker]
        funext i
        change p ∈ Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K)) at hp
        rw [Ideal.mem_span_pair] at hp
        rcases hp with ⟨u, v, rfl⟩
        change MvPolynomial.coeff (exps i) (u * MvPolynomial.X 0 ^ 2 + v * MvPolynomial.X 1 ^ 2) = 0
        rw [MvPolynomial.coeff_add]
        have hlt : exps i 0 < 2 ∧ exps i 1 < 2 := by
          fin_cases i <;> simp [exps, e0, e1, e2, e3]
        have h0 : MvPolynomial.coeff (exps i) (u * MvPolynomial.X 0 ^ 2) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
          have : ¬ Finsupp.single (0 : Fin 2) 2 ≤ exps i := fun h => by
            have := h 0; simp at this; omega
          simp [this]
        have h1 : MvPolynomial.coeff (exps i) (v * MvPolynomial.X 1 ^ 2) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
          have : ¬ Finsupp.single (1 : Fin 2) 2 ≤ exps i := fun h => by
            have := h 1; simp at this; omega
          simp [this]
        rw [h0, h1, add_zero]
  let fromF : (Fin 4 → K) →ₗ[K] DualProd K :=
    { toFun := fun v => Ideal.Quotient.mk I (∑ i : Fin 4, MvPolynomial.monomial (exps i) (v i))
      map_add' := fun u v => by
        rw [← map_add]; congr 1
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change Ideal.Quotient.mk I _ = c • Ideal.Quotient.mk I _
        rw [show c • Ideal.Quotient.mk I (∑ i : Fin 4, MvPolynomial.monomial (exps i) (v i)) =
          Ideal.Quotient.mk I (c • ∑ i : Fin 4, MvPolynomial.monomial (exps i) (v i)) from rfl]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [MvPolynomial.smul_monomial] }
  have hexps_inj : Function.Injective exps := by
    intro i j hij
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hij
    have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hij
    fin_cases i <;> fin_cases j <;> simp [exps, e0, e1, e2, e3] at h0 h1 <;> first | rfl | contradiction
  refine ⟨LinearEquiv.ofLinearMap toF fromF ?_ ?_⟩
  · apply LinearMap.ext; intro v; funext i
    change MvPolynomial.coeff (exps i) (∑ j : Fin 4, MvPolynomial.monomial (exps j) (v j)) = v i
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_monomial]
    · intro j _ hj; simp [MvPolynomial.coeff_monomial, show exps j ≠ exps i from fun h => hj (hexps_inj h)]
    · intro h; exact absurd (Finset.mem_univ i) h
  · apply LinearMap.ext; intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I (∑ i : Fin 4, MvPolynomial.monomial (exps i) (MvPolynomial.coeff (exps i) p)) =
      Ideal.Quotient.mk I p
    symm
    rw [Ideal.Quotient.eq]
    let r : MvPolynomial (Fin 2) K := p - ∑ i : Fin 4, MvPolynomial.monomial (exps i) (MvPolynomial.coeff (exps i) p)
    change r ∈ I
    rw [MvPolynomial.as_sum r]
    refine Ideal.sum_mem I fun d hd => ?_
    have hrc : MvPolynomial.coeff d r ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hbig : 2 ≤ d 0 ∨ 2 ≤ d 1 := by
      by_contra hlt; push Not at hlt
      have hmem : ∃ idx : Fin 4, d = exps idx := by
        have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
        have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
        have hd_eq : ∀ (f : Fin 2 →₀ ℕ), f 0 = d 0 → f 1 = d 1 → d = f := fun f hf0 hf1 => by
          ext k; fin_cases k <;> [exact hf0.symm; exact hf1.symm]
        rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1
        · exact ⟨0, hd_eq _ (by simp [exps, e0, h0]) (by simp [exps, e0, h1])⟩
        · exact ⟨2, hd_eq _ (by simp [exps, e2, h0]) (by simp [exps, e2, h1])⟩
        · exact ⟨1, hd_eq _ (by simp [exps, e1, h0]) (by simp [exps, e1, h1])⟩
        · exact ⟨3, hd_eq _ (by simp [exps, e3, h0]) (by simp [exps, e3, h1])⟩
      have hzero : MvPolynomial.coeff d r = 0 := by
        rcases hmem with ⟨idx, rfl⟩
        change MvPolynomial.coeff (exps idx) (p - ∑ i : Fin 4, MvPolynomial.monomial (exps i) (MvPolynomial.coeff (exps i) p)) = 0
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single idx]
        · simp [MvPolynomial.coeff_monomial]
        · intro j _ hj; simp [MvPolynomial.coeff_monomial, show exps j ≠ exps idx from fun h => hj (hexps_inj h)]
        · intro h; exact absurd (Finset.mem_univ idx) h
      exact hrc hzero
    rcases hbig with h0 | h1
    · have : MvPolynomial.monomial d (MvPolynomial.coeff d r) =
          MvPolynomial.monomial (d - Finsupp.single 0 2) (MvPolynomial.coeff d r) * MvPolynomial.X 0 ^ 2 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d r)) ?_
        ext k; fin_cases k <;> simp <;> omega
      rw [this]
      exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
    · have : MvPolynomial.monomial d (MvPolynomial.coeff d r) =
          MvPolynomial.monomial (d - Finsupp.single 1 2) (MvPolynomial.coeff d r) * MvPolynomial.X 1 ^ 2 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d r)) ?_
        ext k; fin_cases k <;> simp <;> omega
      rw [this]
      exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))

private lemma dualProd_all {K : Type} [Field K] :
    let q := Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K)))
    let x : DualProd K := q (MvPolynomial.X 0)
    let y : DualProd K := q (MvPolynomial.X 1)
    let d1 : (Fin 2 → DualProd K) →ₗ[K] DualProd K :=
      { toFun := fun v => v 0 * x + v 1 * y
        map_add' := fun u v => by simp only [Pi.add_apply]; ring
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, smul_add] }
    Module.finrank K (DualProd K) = 4 ∧
    Module.finrank K (LinearMap.ker (dualProdAug K)) = 3 ∧
    LinearMap.range d1 = LinearMap.ker (dualProdAug K) ∧
    Module.finrank K (LinearMap.ker d1) = 5 := by
  intro q x y d1
  obtain ⟨e4⟩ := dualProd_equiv (K := K)
  have : FiniteDimensional K (DualProd K) := Module.Finite.equiv e4.symm
  have hfinA : Module.finrank K (DualProd K) = 4 := by
    rw [LinearEquiv.finrank_eq e4, Module.finrank_pi_fintype]; simp
  have haug_surj : Function.Surjective (dualProdAug K) := fun c =>
    ⟨q (MvPolynomial.C c), by change MvPolynomial.aeval (0 : Fin 2 → K) (MvPolynomial.C c) = c; simp⟩
  have hfin_ker : Module.finrank K (LinearMap.ker (dualProdAug K)) = 3 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (dualProdAug K)
    rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self, hfinA] at hr
    omega
  have hrange : LinearMap.range d1 = LinearMap.ker (dualProdAug K) := by
    let I : Ideal (MvPolynomial (Fin 2) K) :=
      Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))
    ext a; constructor
    · rintro ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      obtain ⟨p0, hp0⟩ := Ideal.Quotient.mk_surjective (v 0)
      obtain ⟨p1, hp1⟩ := Ideal.Quotient.mk_surjective (v 1)
      change dualProdAug K (v 0 * q (MvPolynomial.X 0) + v 1 * q (MvPolynomial.X 1)) = 0
      rw [← hp0, ← hp1, ← map_mul, ← map_mul, ← map_add]
      change MvPolynomial.aeval (0 : Fin 2 → K) (p0 * MvPolynomial.X 0 + p1 * MvPolynomial.X 1) = 0
      simp
    · intro ha
      rw [LinearMap.mem_ker] at ha
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective a
      rw [← hp] at ha
      have hconst : MvPolynomial.coeff 0 p = 0 := by
        have h0 : MvPolynomial.aeval (0 : Fin 2 → K) p = 0 := ha
        rw [MvPolynomial.as_sum p, map_sum] at h0
        have heq : (∑ x ∈ p.support, MvPolynomial.aeval (0 : Fin 2 → K)
            (MvPolynomial.monomial x (MvPolynomial.coeff x p))) = MvPolynomial.coeff 0 p := by
          by_cases hm : (0 : Fin 2 →₀ ℕ) ∈ p.support
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro x _ hx
              rw [MvPolynomial.aeval_monomial]
              have hne : ∃ i : Fin 2, x i ≠ 0 := by
                by_contra h; push Not at h; exact hx (Finsupp.ext h)
              rcases hne with ⟨i, hi⟩
              have hp0 : x.prod (fun n e => (0 : Fin 2 → K) n ^ e) = 0 := by
                rw [Finsupp.prod]
                exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
              rw [hp0, mul_zero]
            · intro h; exact absurd hm h
          · rw [MvPolynomial.notMem_support_iff.mp hm]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hx0 : x ≠ 0 := fun h => hm (h ▸ hx)
            rw [MvPolynomial.aeval_monomial]
            have hne : ∃ i : Fin 2, x i ≠ 0 := by
              by_contra h; push Not at h; exact hx0 (Finsupp.ext h)
            rcases hne with ⟨i, hi⟩
            have hp0 : x.prod (fun n e => (0 : Fin 2 → K) n ^ e) = 0 := by
              rw [Finsupp.prod]
              exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
            rw [hp0, mul_zero]
        rwa [← heq]
      have hdecomp : ∃ p0 p1 : MvPolynomial (Fin 2) K,
          p - (p0 * MvPolynomial.X 0 + p1 * MvPolynomial.X 1) ∈ I := by
        have hp_eq : p = ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) :=
          MvPolynomial.as_sum p
        rw [hp_eq]
        have hstep : ∀ d ∈ p.support, ∃ p0 p1 : MvPolynomial (Fin 2) K,
            MvPolynomial.monomial d (MvPolynomial.coeff d p) = p0 * MvPolynomial.X 0 + p1 * MvPolynomial.X 1 := by
          intro d hd
          have hd0 : d ≠ 0 := fun h => by
            subst h; exact MvPolynomial.mem_support_iff.mp hd hconst
          by_cases h0 : 1 ≤ d 0
          · refine ⟨MvPolynomial.monomial (d - Finsupp.single 0 1) (MvPolynomial.coeff d p), 0, ?_⟩
            rw [zero_mul, add_zero, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d p)) ?_
            ext k; fin_cases k <;> simp <;> omega
          · have h1 : 1 ≤ d 1 := by
              by_contra hlt; apply hd0; ext k; fin_cases k <;> simp <;> omega
            refine ⟨0, MvPolynomial.monomial (d - Finsupp.single 1 1) (MvPolynomial.coeff d p), ?_⟩
            rw [zero_mul, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d p)) ?_
            ext k; fin_cases k <;> simp <;> omega
        choose p0 p1 hpp using fun d : p.support => hstep d.val d.prop
        refine ⟨∑ d : p.support, p0 d, ∑ d : p.support, p1 d, ?_⟩
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        have hsum_eq : (∑ d : p.support, (p0 d * MvPolynomial.X 0 + p1 d * MvPolynomial.X 1)) =
            ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) := by
          rw [← Finset.sum_coe_sort p.support]
          exact Finset.sum_congr rfl fun d _ => (hpp d).symm
        rw [hsum_eq, sub_self]; exact I.zero_mem
      obtain ⟨p0, p1, hmem⟩ := hdecomp
      refine ⟨![q p0, q p1], ?_⟩
      change q p0 * q (MvPolynomial.X 0) + q p1 * q (MvPolynomial.X 1) = a
      rw [← hp, ← map_mul, ← map_mul, ← map_add]
      exact (Ideal.Quotient.eq.mpr hmem).symm
  have hfin_ker1 : Module.finrank K (LinearMap.ker d1) = 5 := by
    have hr := LinearMap.finrank_range_add_finrank_ker d1
    rw [hrange, hfin_ker, Module.finrank_pi_fintype] at hr
    have hdom : (∑ _i : Fin 2, Module.finrank K (DualProd K)) = 8 := by simp [hfinA]
    omega
  exact ⟨hfinA, hfin_ker, hrange, hfin_ker1⟩

end OMAMo432685Proof

theorem OMA.solution : type_of% @OMA.S_mo_432685.main :=
  ⟨fun _ _ f hf r φ ψ h1 h2 => OMAMo432685Proof.eisenbud_all f hf r φ ψ h1 h2,
   fun _ _ n hn => OMAMo432685Proof.truncPoly_all n hn,
   fun _ _ => OMAMo432685Proof.dualProd_all⟩
