import OMAStatements.S_mo_354588
import Mathlib

namespace OMA.P_mo_354588

open Polynomial

/-- The base ring Q[t][x]; t is `C X`, x is `X`. -/
abbrev R : Type := Polynomial (Polynomial ℚ)

/-- constant term -/
noncomputable def eps : R →+* ℚ := (evalRingHom (0 : ℚ)).comp (evalRingHom (0 : Polynomial ℚ))

/-- the substitution t -> t x, x -> x -/
noncomputable def sig : R →+* R :=
  eval₂RingHom (eval₂RingHom (C.comp C) (C X * X)) X

noncomputable def P : Ideal R := RingHom.ker eps
noncomputable def Q : Ideal R := RingHom.ker (evalRingHom (0 : Polynomial ℚ))

instance : P.IsPrime := RingHom.ker_isPrime eps
instance : Q.IsPrime := RingHom.ker_isPrime (evalRingHom (0 : Polynomial ℚ))

lemma key : (evalRingHom (0 : Polynomial ℚ)).comp sig = (C : ℚ →+* Polynomial ℚ).comp eps := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_) ?_
  · simp [sig, eps]
  · simp [sig, eps]

lemma sig_eval (p : R) : (sig p).eval 0 = C (eps p) := by
  have := congrArg (fun g => g p) key
  simpa using this

lemma hPQ : P = Q.comap sig := by
  ext p
  simp only [P, Q, Ideal.mem_comap, RingHom.mem_ker, coe_evalRingHom]
  rw [sig_eval, C_eq_zero]

def A : Type := Localization.AtPrime P
def B : Type := Localization.AtPrime Q

noncomputable instance : CommRing A := inferInstanceAs (CommRing (Localization.AtPrime P))
noncomputable instance : CommRing B := inferInstanceAs (CommRing (Localization.AtPrime Q))
instance : IsDomain A := inferInstanceAs (IsDomain (Localization.AtPrime P))
instance : IsDomain B := inferInstanceAs (IsDomain (Localization.AtPrime Q))
instance : IsLocalRing A := inferInstanceAs (IsLocalRing (Localization.AtPrime P))
instance : IsLocalRing B := inferInstanceAs (IsLocalRing (Localization.AtPrime Q))
noncomputable instance : Algebra R A := inferInstanceAs (Algebra R (Localization.AtPrime P))
noncomputable instance : Algebra R B := inferInstanceAs (Algebra R (Localization.AtPrime Q))
instance : IsLocalization.AtPrime A P :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime P) P)
instance : IsLocalization.AtPrime B Q :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime Q) Q)

noncomputable def f : A →+* B := Localization.localRingHom P Q sig hPQ

lemma f_alg (p : R) : f (algebraMap R A p) = algebraMap R B (sig p) :=
  Localization.localRingHom_to_map P Q sig hPQ p

instance : IsLocalHom f :=
  inferInstanceAs (IsLocalHom (Localization.localRingHom P Q sig hPQ))

instance : IsIntegrallyClosed A :=
  isIntegrallyClosed_of_isLocalization A P.primeCompl P.primeCompl_le_nonZeroDivisors
instance : IsIntegrallyClosed B :=
  isIntegrallyClosed_of_isLocalization B Q.primeCompl Q.primeCompl_le_nonZeroDivisors

lemma algA_inj : Function.Injective (algebraMap R A) :=
  IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
lemma algB_inj : Function.Injective (algebraMap R B) :=
  IsLocalization.injective B Q.primeCompl_le_nonZeroDivisors

/-- the inverse substitution t -> t / x, x -> x, into a field -/
noncomputable def rho {K : Type} [Field K] (i : R →+* K) : R →+* K :=
  eval₂RingHom (eval₂RingHom (i.comp (C.comp C)) (i (C X) / i X)) (i X)

lemma rho_sig {K : Type} [Field K] (i : R →+* K) (hi : i X ≠ 0) :
    (rho i).comp sig = i := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_) ?_
  · simp [sig, rho, div_mul_cancel₀ _ hi]
  · simp [sig, rho]

lemma sig_inj : Function.Injective sig := by
  have h := rho_sig (algebraMap R (FractionRing R))
    (by simpa using (X_ne_zero : (X : R) ≠ 0))
  intro a b hab
  apply IsFractionRing.injective R (FractionRing R)
  rw [← h]
  simp [hab]

lemma f_inj : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have h1 : f (IsLocalization.mk' A p s) * f (algebraMap R A s) = algebraMap R B (sig p) := by
    rw [← map_mul, IsLocalization.mk'_spec, f_alg]
  rw [ha, zero_mul] at h1
  have h2 : sig p = 0 := algB_inj (by rw [← h1, map_zero])
  have : p = 0 := sig_inj (by rw [h2, map_zero])
  rw [this, IsLocalization.mk'_zero]

noncomputable def F : FractionRing A →+* FractionRing B :=
  OMA.S_mo_354588.onFrac (A := A) (B := B) f f_inj

lemma onFrac_alg (a : A) :
    F (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (f a) :=
  by unfold F OMA.S_mo_354588.onFrac; exact IsFractionRing.lift_algebraMap _ _

lemma onFrac_surj : Function.Surjective F := by
  set iA : R →+* FractionRing A := (algebraMap A (FractionRing A)).comp (algebraMap R A) with hiA
  set iB : R →+* FractionRing B := (algebraMap B (FractionRing B)).comp (algebraMap R B) with hiB
  have hXB : iB X ≠ 0 := by
    have : Function.Injective iB :=
      (IsFractionRing.injective B (FractionRing B)).comp algB_inj
    intro h0
    exact X_ne_zero (this (by rw [h0, map_zero]))
  have h1 : F.comp iA = iB.comp sig := by
    refine RingHom.ext fun p => ?_
    simp only [hiA, hiB, RingHom.comp_apply]
    rw [onFrac_alg, f_alg]
  -- every iB p is in the range
  have h2 : ∀ p : R, iB p ∈ F.range := by
    intro p
    have h3 := rho_sig (K := FractionRing B) iB hXB
    -- iB = rho iB ∘ sig, and rho iB takes values in the range
    have h4 : ∀ q : R, rho iB q ∈ F.range := by
      have hx : iB X ∈ F.range := ⟨iA X, by
        have := congrArg (fun g => g X) h1
        simpa [sig] using this⟩
      have ht : iB (C X) / iB X ∈ F.range := by
        refine ⟨iA (C X) / (iA X) ^ 2, ?_⟩
        have e1 := congrArg (fun g => g X) h1
        have e2 := congrArg (fun g => g (C X)) h1
        simp only [RingHom.comp_apply] at e1 e2
        have s1 : sig X = X := by simp [sig]
        have s2 : sig (C X) = C X * X := by simp [sig]
        rw [map_div₀, map_pow, e1, e2, s1, s2, map_mul]
        field_simp
      have hc : ∀ c : ℚ, iB (C (C c)) ∈ F.range := fun c => ⟨iA (C (C c)), by
        have := congrArg (fun g => g (C (C c))) h1
        simpa [sig] using this⟩
      have h5 : ∀ a : Polynomial ℚ,
          (eval₂RingHom (iB.comp (C.comp C)) (iB (C X) / iB X)) a ∈ F.range := by
        intro a
        induction a using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply]
          exact mul_mem (hc a) (pow_mem ht n)
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial]
        simp only [rho, map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
        exact mul_mem (h5 a) (pow_mem hx n)
    have h6 := congrArg (fun g => g p) h3
    simp only [RingHom.comp_apply] at h6
    rw [← h6]
    exact h4 _
  have h7 : ∀ b : B, algebraMap B (FractionRing B) b ∈ F.fieldRange := by
    intro b
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl b
    have e : algebraMap B (FractionRing B) (IsLocalization.mk' B p s) = iB p / iB s := by
      have hs : iB s ≠ 0 := by
        have : Function.Injective iB :=
          (IsFractionRing.injective B (FractionRing B)).comp algB_inj
        intro h0
        have hs0 : (s : R) = 0 := this (by rw [h0, map_zero])
        exact s.2 (by rw [hs0]; exact Ideal.zero_mem _)
      rw [eq_div_iff hs]
      simp only [hiB, RingHom.comp_apply]
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [e]
    exact div_mem (h2 p) (h2 s)
  intro z
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  have : algebraMap B (FractionRing B) b / algebraMap B (FractionRing B) c
      ∈ F.fieldRange := div_mem (h7 b) (h7 c)
  exact this

lemma degree_frac : OMA.S_mo_354588.degree (k := FractionRing A) (L := FractionRing B) F = 1 := by
  unfold OMA.S_mo_354588.degree
  letI := F.toAlgebra
  have hb : Function.Bijective (Algebra.linearMap (FractionRing A) (FractionRing B)) :=
    ⟨RingHom.injective F, onFrac_surj⟩
  rw [← (LinearEquiv.ofBijective _ hb).rank_eq, Module.rank_self]

lemma degree_res : ¬ OMA.S_mo_354588.degree (k := IsLocalRing.ResidueField A) (L := IsLocalRing.ResidueField B)
    (IsLocalRing.ResidueField.map (R := A) (S := B) f) ≤ 1 := by
  unfold OMA.S_mo_354588.degree
  letI := (IsLocalRing.ResidueField.map f).toAlgebra
  intro h
  rw [rank_le_one_iff] at h
  obtain ⟨v0, hv0⟩ := h
  obtain ⟨r1, hr1⟩ := hv0 1
  obtain ⟨r2, hr2⟩ := hv0 (IsLocalRing.residue B (algebraMap R B (C X)))
  have hr1' : r1 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr1
    exact zero_ne_one hr1
  have hv : v0 = r1⁻¹ • (1 : IsLocalRing.ResidueField B) := by
    rw [← hr1, smul_smul, inv_mul_cancel₀ hr1', one_smul]
  rw [hv, smul_smul, Algebra.smul_def, mul_one] at hr2
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (r2 * r1⁻¹)
  rw [← ha] at hr2
  change IsLocalRing.ResidueField.map f (IsLocalRing.residue A a) = _ at hr2
  rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff] at hr2
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have h1 : (f (IsLocalization.mk' A p s) - algebraMap R B (C X)) * algebraMap R B (sig s)
      = algebraMap R B (sig p - C X * sig s) := by
    rw [sub_mul, ← f_alg, ← map_mul, IsLocalization.mk'_spec, f_alg, map_sub, map_mul, f_alg]
  have h2 : algebraMap R B (sig p - C X * sig s) ∈ IsLocalRing.maximalIdeal B := by
    rw [← h1]
    exact Ideal.mul_mem_right _ _ hr2
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff B Q] at h2
  have h3 : (sig p - C X * sig s).eval 0 = 0 := h2
  rw [eval_sub, eval_mul, sig_eval, sig_eval, eval_C] at h3
  have hs : eps s ≠ 0 := s.2
  have h4 := congrArg (fun q : Polynomial ℚ => q.coeff 1) h3
  simp at h4
  exact hs h4

end OMA.P_mo_354588

open OMA.P_mo_354588 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  intro h
  have h1 := h A B f f_inj
  have h2 : OMA.S_mo_354588.degree (k := FractionRing A) (L := FractionRing B)
      (OMA.S_mo_354588.onFrac (A := A) (B := B) f f_inj) = 1 := degree_frac
  rw [h2] at h1
  exact degree_res h1
