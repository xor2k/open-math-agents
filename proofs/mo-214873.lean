import OMAStatements.S_mo_214873
import Mathlib

/- The root-weighted Mertens bounds are from Erdos976.erdos_976.variants.erdos. -/

namespace OMA.Growth976
open Finset Real Polynomial Filter
theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hf] at h
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
  linarith

end OMA.Growth976

section
namespace OMA.Kummer975

open Polynomial NumberField Ideal
open scoped NumberField

private noncomputable def linearFactorEquiv {F : Type*} [Field F] [DecidableEq F] (g : F[X]) (hg : g ≠ 0) :
    {r : F // g.IsRoot r} ≃
      {Q : (UniqueFactorizationMonoid.normalizedFactors g).toFinset // Q.val.natDegree = 1} where
  toFun r := ⟨⟨X - C r.val, by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr r.property⟩⟩,
      natDegree_X_sub_C _⟩
  invFun Q := ⟨-Q.val.val.coeff 0, by
    obtain ⟨_, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    have e := eq_X_add_C_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr Q.property)
    apply dvd_iff_isRoot.mp
    convert! hd using 1
    simp [hm.leadingCoeff] at e
    simpa using e.symm⟩
  left_inv r := by ext; simp
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨_, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    simpa [hm.leadingCoeff] using (eq_X_add_C_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr Q.property)).symm

private def primesEquiv {K : Type*} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    {P : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) // P.val.inertiaDeg ℤ = 1} ≃
      {P : Ideal (𝓞 K) // P.absNorm = p} where
  toFun P := ⟨P.val.val, by
    have : P.val.val.IsPrime := P.val.property.1
    have : P.val.val.LiesOver (Ideal.span {(p : ℤ)}) := P.val.property.2
    simpa [P.property] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val.val).symm⟩
  invFun P := by
    have hprime : P.val.absNorm.Prime := P.property.symm ▸ hp
    have : P.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm hprime
    have : P.val.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨by simpa only [P.property] using Ideal.span_singleton_absNorm hprime⟩
    refine ⟨⟨P.val, inferInstance, inferInstance⟩, ?_⟩
    apply (Nat.pow_right_injective hp.one_lt)
    simpa [P.property] using Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def rootIdealEquiv {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (p : ℕ) [hp : Fact p.Prime] (good : ¬ p ∣ RingOfIntegers.exponent θ) :
    {r : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {P : Ideal (𝓞 K) // P.absNorm = p} := by
  classical
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod good
  apply (linearFactorEquiv _ (Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans
  apply Equiv.trans _ (primesEquiv p hp.out)
  refine Equiv.subtypeEquiv e.symm (fun Q => ?_)
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' good Q.property]

end OMA.Kummer975
end

section
namespace OMA.Field975

open Polynomial NumberField
open scoped NumberField

/-- Changing variables by a unit identifies the integral normalization over the rationals. -/
theorem irreducible_normalization (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible (f.integralNormalization.map (Int.castRingHom ℚ)) := by
  let a : ℚ := f.leadingCoeff
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast leadingCoeff_ne_zero.mpr hf.ne_zero
  let : Invertible a := invertibleOfNonzero ha
  let e := Polynomial.algEquivCMulXAddC a 0
  apply (MulEquiv.irreducible_iff e).mp
  have he : e (f.integralNormalization.map (Int.castRingHom ℚ)) =
      C (a ^ (f.natDegree - 1)) * f.map (Int.castRingHom ℚ) := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    ext j
    simp only [comp_C_mul_X_coeff, coeff_map, coeff_C_mul, Int.coe_castRingHom, a]
    rw [mul_comm ((f.leadingCoeff : ℚ) ^ _) _]
    exact_mod_cast f.integralNormalization_coeff_mul_leadingCoeff_pow j hd
  rw [he]
  apply (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)).map C)).mpr
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd.ne')).mp hf

noncomputable def scaledRoots (f : ℤ[X]) (hd : 0 < f.natDegree) (p : ℕ) [Fact p.Prime]
    (good : (f.leadingCoeff : ZMod p) ≠ 0) :
    {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {r : ZMod p // (f.integralNormalization.map (Int.castRingHom (ZMod p))).IsRoot r} := by
  apply Equiv.subtypeEquiv (Equiv.mulLeft₀ (f.leadingCoeff : ZMod p) good)
  intro r
  simp only [Polynomial.IsRoot, eval_map, Equiv.mulLeft₀_apply]
  rw [show (f.leadingCoeff : ZMod p) = (Int.castRingHom (ZMod p)) f.leadingCoeff from rfl,
    f.integralNormalization_eval₂_leadingCoeff_mul hd]
  simp [good]

lemma exponent_pos {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : (minpoly ℤ θ).natDegree = Module.finrank ℚ K) :
    0 < RingOfIntegers.exponent θ := by
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hfull : Module.finrank ℤ A.toSubmodule = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) = _
    rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim,
      hθ, RingOfIntegers.rank]
  let U := (𝓞 K) ⧸ A.toSubmodule
  have : Finite U := Submodule.finiteQuotientOfFreeOfRankEq _ hfull
  let m := Nat.card U
  have hm : 0 < m := Nat.card_pos
  have hmθ : (m : 𝓞 K) ∈ conductor ℤ θ := by
    apply mem_conductor_iff.mpr
    intro b
    change (m : 𝓞 K) * b ∈ A.toSubmodule
    rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero]
    change A.toSubmodule.mkQ (m • b) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  rw [RingOfIntegers.exponent_eq_sInf]
  exact (Nat.sInf_mem (show {d : ℕ | 0 < d ∧ (d : 𝓞 K) ∈ conductor ℤ θ}.Nonempty from
    ⟨m, hm, hmθ⟩)).1

private lemma original_isRoot_cast (f : ℤ[X]) (p r : ℕ) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (r : ZMod p) ↔
      (p : ℤ) ∣ f.eval (r : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Polynomial.IsRoot, eval_map]
  have he := eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) (r : ℤ)
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using congrArg (· = 0) he |>.to_iff

theorem root_count (f : ℤ[X]) (p : ℕ) [NeZero p] :
    Nat.count (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)) p =
      Nat.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r} := by
  classical
  rw [Nat.count_eq_card_fintype]
  have aux (A : Type) (i : Fintype A) : @Fintype.card A i = Nat.card A :=
    (@Nat.card_eq_fintype_card A i).symm
  rw [aux]
  apply Nat.card_congr
  exact {
    toFun := fun r => ⟨r.val, (original_isRoot_cast f p r.val).mpr r.property.2⟩
    invFun := fun r => ⟨r.val.val, ZMod.val_lt _, (original_isRoot_cast f p _).mp
      (by simpa only [ZMod.natCast_zmod_val] using r.property)⟩
    left_inv := fun r => Subtype.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.property.1])
    right_inv := fun r => Subtype.ext (ZMod.natCast_zmod_val _)
  }

noncomputable abbrev definingPolynomial (f : ℤ[X]) := f.integralNormalization.map (Int.castRingHom ℚ)

abbrev canonicalField (f : ℤ[X]) := AdjoinRoot (definingPolynomial f)

theorem canonical_link (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (definingPolynomial f))] :
    ∃ M : ℕ, 0 < M ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M →
        Nat.count (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)) p =
          Nat.card {I : Ideal (𝓞 (canonicalField f)) // I.absNorm = p} := by
  let g := f.integralNormalization
  let F := g.map (Int.castRingHom ℚ)
  have irr : Irreducible F := irreducible_normalization f hf hd
  let K := AdjoinRoot F
  let x := AdjoinRoot.root F
  have mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hx : Polynomial.aeval x g = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change Polynomial.aeval (AdjoinRoot.root F) F = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root F
  have hxint : IsIntegral ℤ x := ⟨g, mon, hx⟩
  let θ : 𝓞 K := ⟨x, hxint⟩
  have hmin : minpoly ℤ θ = g := by
    rw [← RingOfIntegers.minpoly_coe]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ x).map (algebraMap ℤ ℚ) = F
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxint]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (mon.map _) irr.ne_zero
  have hdeg : (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
    rw [hmin, (AdjoinRoot.powerBasis irr.ne_zero).finrank]
    exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective g).symm
  refine ⟨f.leadingCoeff.natAbs * RingOfIntegers.exponent θ,
    Nat.mul_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero))
      (exponent_pos θ hdeg), ?_⟩
  intro p hp good
  let : Fact p.Prime := ⟨hp⟩
  have h1 : ¬ p ∣ f.leadingCoeff.natAbs := fun h => good (dvd_mul_of_dvd_left h _)
  have h2 : ¬ p ∣ RingOfIntegers.exponent θ := fun h => good (dvd_mul_of_dvd_right h _)
  have hnon : (f.leadingCoeff : ZMod p) ≠ 0 := by
    intro h
    exact h1 (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
  rw [root_count]
  apply Nat.card_congr
  apply (scaledRoots f hd p hnon).trans
  simpa [hmin] using OMA.Kummer975.rootIdealEquiv θ p h2

end OMA.Field975
end

section
namespace OMA.Companion975

open Polynomial Finset

def vEval {R : Type*} [CommRing R] {d : ℕ} (r : R) (b : Fin d → ℤ) : R :=
  ∑ i, (b i : R) * r ^ i.val

/-- Columns of multiplication by the integral element aX on the original power coordinates. -/
def column (f : ℤ[X]) (i j : Fin f.natDegree) : ℤ :=
  if i.val + 1 < f.natDegree then (if j.val = i.val + 1 then f.leadingCoeff else 0)
  else - f.coeff j.val

def T (f : ℤ[X]) (b : Fin f.natDegree → ℤ) (j : Fin f.natDegree) : ℤ :=
  ∑ i, b i * column f i j

def matrix (f : ℤ[X]) (b : Fin f.natDegree → ℤ) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  fun i j => (T f)^[j.val] b i

private lemma eval_column {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (i : Fin f.natDegree) :
    vEval r (column f i) = (f.leadingCoeff : R) * r ^ (i.val + 1) := by
  classical
  by_cases hi : i.val + 1 < f.natDegree
  · let t : Fin f.natDegree := ⟨i.val + 1, hi⟩
    have ee (j : Fin f.natDegree) : (j.val = i.val + 1) ↔ j = t :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [vEval, column, hi, ee, t, ite_mul]
  · have he : i.val + 1 = f.natDegree := by omega
    rw [eval₂_eq_sum_range, sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hr
    simp only [Int.coe_castRingHom, coeff_natDegree] at hr
    simp only [vEval, column, if_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    rw [he]
    linear_combination -hr

lemma eval_T {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (b : Fin f.natDegree → ℤ) :
    vEval r (T f b) = ((f.leadingCoeff : R) * r) * vEval r b := by
  classical
  simp only [vEval, T, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change (b i : R) * vEval r (column f i) = _
  rw [eval_column f r hr, pow_succ]
  ring

lemma eval_iterate {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (b : Fin f.natDegree → ℤ) (j : ℕ) :
    vEval r ((T f)^[j] b) = ((f.leadingCoeff : R) * r) ^ j * vEval r b := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', eval_T f r hr, ih, pow_succ']; ring

private lemma eval_coeffs_zero {R : Type*} [Field R] [Algebra ℚ R] {d : ℕ} (r : R)
    (basis : LinearIndependent ℚ (fun i : Fin d => r ^ i.val)) (b : Fin d → ℤ)
    (zero : vEval r b = 0) : b = 0 := by
  apply _root_.funext
  intro i
  have hz := (Fintype.linearIndependent_iff.mp basis) (fun j => (b j : ℚ))
  have zero' : ∑ j : Fin d, (b j : ℚ) • r ^ j.val = 0 := by
    simpa [Algebra.smul_def, vEval] using zero
  exact_mod_cast hz zero' i

private lemma eval_lincomb {R : Type*} [CommRing R] {d : ℕ} (r : R)
    (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) :
    vEval r (∑ i, g i • M.col i) = ∑ i, (g i : R) * vEval r (M.col i) := by
  classical
  simp only [vEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma det_ne_zero (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (b : Fin f.natDegree → ℤ) (hb : b ≠ 0) : (matrix f b).det ≠ 0 := by
  classical
  let F := f.map (Int.castRingHom ℚ)
  have irr : Irreducible F :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd)).mp hf
  let : Fact (Irreducible F) := ⟨irr⟩
  let r := AdjoinRoot.root F
  have hr : f.eval₂ (Int.castRingHom (AdjoinRoot F)) r = 0 := by
    have heq : (AdjoinRoot.of F).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AdjoinRoot F) := Subsingleton.elim _ _
    simpa only [F, Polynomial.eval₂_map, heq] using AdjoinRoot.eval₂_root F
  have e : F.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) _
  have hlin : LinearIndependent ℚ (fun i : Fin F.natDegree => r ^ i.val) := by
    let pb := AdjoinRoot.powerBasis irr.ne_zero
    have heq : (fun i : Fin F.natDegree => r ^ i.val) = pb.basis :=
      _root_.funext fun i => (pb.basis_eq_pow i).symm
    rw [heq]
    exact pb.basis.linearIndependent
  have basis : LinearIndependent ℚ (fun i : Fin f.natDegree => r ^ i.val) := by
    exact hlin.comp (Fin.cast e.symm) (Fin.cast_injective _)
  have vne : vEval r b ≠ 0 := fun z => hb (eval_coeffs_zero r basis b z)
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    Fintype.linearIndependent_iff]
  intro g hg i
  have hzero := congrArg (vEval r) hg
  rw [eval_lincomb] at hzero
  have hcol (j : Fin f.natDegree) :
      vEval r ((matrix f b).col j) = ((f.leadingCoeff : AdjoinRoot F) * r) ^ j.val * vEval r b :=
    eval_iterate f r hr b j.val
  simp only [hcol, ← mul_assoc, ← Finset.sum_mul] at hzero
  have heval0 : vEval r (0 : Fin f.natDegree → ℤ) = 0 := by simp [vEval]
  rw [heval0] at hzero
  have hz := (mul_eq_zero.mp hzero).resolve_right vne
  let coeff (j : Fin f.natDegree) := g j * f.leadingCoeff ^ j.val
  have rel : vEval r coeff = 0 := by
    simpa [vEval, coeff, mul_pow, mul_assoc] using hz
  have hc := congrFun (eval_coeffs_zero r basis coeff rel) i
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))

/-- One common bound on the column sums of multiplication by aX. -/
private def stepSize (f : ℤ[X]) : ℕ :=
  1 + ∑ j, ∑ i, (column f i j).natAbs

private lemma step_bound (f : ℤ[X]) (t : ℕ) (b : Fin f.natDegree → ℤ)
    (hb : ∀ i, (b i).natAbs ≤ t) (j : Fin f.natDegree) : (T f b j).natAbs ≤ stepSize f * t := by
  have hcol := Finset.single_le_sum (f := fun j : Fin f.natDegree => ∑ i, (column f i j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    (T f b j).natAbs ≤ ∑ i, (b i * column f i j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i, (column f i j).natAbs * t := Finset.sum_le_sum fun i _ => by
      rw [Int.natAbs_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hb i)
    _ ≤ stepSize f * t := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (le_trans hcol (by unfold stepSize; omega))

private lemma iterate_bound (f : ℤ[X]) (t : ℕ) (b : Fin f.natDegree → ℤ)
    (hb : ∀ i, (b i).natAbs ≤ t) (j : ℕ) (i : Fin f.natDegree) :
    ((T f)^[j] b i).natAbs ≤ stepSize f ^ j * t := by
  induction j generalizing i with
  | zero => simpa using hb i
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact step_bound f _ _ ih i

lemma determinant_bound (f : ℤ[X]) :
    ∃ K : ℕ, ∀ (t : ℕ) (b : Fin f.natDegree → ℤ), (∀ i, (b i).natAbs ≤ t) →
      (matrix f b).det.natAbs ≤ K * t ^ f.natDegree := by
  classical
  let d := f.natDegree
  let A := stepSize f ^ d
  refine ⟨Fintype.card (Equiv.Perm (Fin d)) * A ^ d, ?_⟩
  intro t b hb
  have entry (i j : Fin d) : ((matrix f b) i j).natAbs ≤ A * t := by
    apply (iterate_bound f t b hb j.val i).trans
    have hpos : 0 < stepSize f := by unfold stepSize; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos j.isLt.le)
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (A * t) ^ d := Finset.sum_le_sum fun σ _ => by
      rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, (matrix f b) (σ i) i) ≤ _
      rw [map_prod]
      exact (Finset.prod_le_prod' (fun i _ => entry (σ i) i)).trans_eq (by simp)
    _ = _ := by simp [d, mul_pow, mul_assoc]

lemma columns_divisible (f : ℤ[X]) (q r : ℕ) (b : Fin f.natDegree → ℤ)
    (hroot : (q : ℤ) ∣ f.eval (r : ℤ))
    (hzero : ∑ i, (b i : ZMod q) * (r : ZMod q) ^ i.val = 0) (j : Fin f.natDegree) :
    (q : ℤ) ∣ ∑ i, (r : ℤ) ^ i.val * matrix f b i j := by
  have hr : f.eval₂ (Int.castRingHom (ZMod q)) (r : ZMod q) = 0 := by
    have h := Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod q)) (r : ℤ)
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      h.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hroot)
  have ev := eval_iterate f (r : ZMod q) hr b j.val
  change vEval (r : ZMod q) b = 0 at hzero
  rw [hzero, mul_zero] at ev
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  simpa [vEval, matrix, mul_comm] using ev

end OMA.Companion975
end

section
/- Each distinct root at which a coefficient vector vanishes forces a separate
factor of p in its norm determinant. A Vandermonde matrix separates the roots. -/
namespace OMA.Charge976
open Finset Matrix Polynomial

theorem rows_dvd {d p : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (s : Finset (Fin d))
    (h : ∀ i ∈ s, ∀ j, (p:ℤ) ∣ M i j) : (p:ℤ)^s.card ∣ M.det := by
  classical
  let a (i : Fin d) : ℤ := if i ∈ s then p else 1
  let N : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if hi : i ∈ s then (h i hi j).choose else M i j
  have eq : M = diagonal a * N := by
    ext i j
    simp only [diagonal_mul]
    by_cases hi : i ∈ s
    · simpa [a,N,hi] using (h i hi j).choose_spec
    · simp [a,N,hi]
  rw [eq,det_mul,det_diagonal]
  have prod : (∏ i, a i) = (p:ℤ)^s.card := by
    simp [a]
  rw [prod]
  exact dvd_mul_right _ _

theorem root_charge {d p : ℕ} (hp : p.Prime) (hdp : d ≤ p)
    (A : Matrix (Fin d) (Fin d) ℤ) (s : Finset ℕ)
    (hs : s ⊆ range p) (hsd : s.card ≤ d)
    (hz : ∀ r ∈ s, ∀ j, (p:ℤ) ∣ ∑ i : Fin d, (r:ℤ)^i.val * A i j) :
    p^s.card ∣ A.det.natAbs := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,hst,htp,htd⟩ := exists_subsuperset_card_eq hs hsd (by simpa using hdp : d ≤ (range p).card)
  let e := (t.equivFinOfCardEq htd).symm
  let v (i : Fin d) : ℤ := (e i).val
  let V := vandermonde v
  let I := univ.filter fun i : Fin d => (e i).val ∈ s
  have hI : I.card = s.card := by
    apply card_bij (fun i _ => (e i).val)
    · intro i hi; exact (mem_filter.mp hi).2
    · intro i _ j _ he; exact e.injective (Subtype.ext he)
    · intro r hr
      let i := e.symm ⟨r,hst hr⟩
      have hi : e i = ⟨r,hst hr⟩ := e.apply_symm_apply _
      exact ⟨i, mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hr⟩, congrArg Subtype.val hi⟩
  have hr : ∀ i ∈ I, ∀ j : Fin d, (p:ℤ) ∣ (V*A) i j := by
    intro i hi j
    exact hz (e i).val (mem_filter.mp hi).2 j
  have div := rows_dvd (V*A) I hr
  rw [hI,det_mul] at div
  have hn : ¬ p ∣ V.det.natAbs := by
    intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd V.det p).mpr (Int.natCast_dvd.mpr h)
    have eq : (V.det : ZMod p) = (vandermonde fun i => ((e i).val : ZMod p)).det := by
      rw [Int.cast_det]; congr 1; ext i j; simp [V,v,vandermonde_apply]
    rw [eq] at z
    apply (det_vandermonde_ne_zero_iff (v:=fun i : Fin d => ((e i).val : ZMod p))).mpr ?_ z
    intro i j he
    apply e.injective
    apply Subtype.ext
    have hi : (e i).val < p := mem_range.mp (htp (e i).property)
    have hj : (e j).val < p := mem_range.mp (htp (e j).property)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val he
  have dnat : p^s.card ∣ V.det.natAbs*A.det.natAbs := by
    rw [←Int.natAbs_mul,←Int.natCast_dvd]
    simpa only [Nat.cast_pow] using div
  exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_left dnat

end OMA.Charge976
end

section
/- Short evaluation vectors and the size of their integer boxes. -/

namespace OMA.Box975
open Finset
open scoped BigOperators

/-- The largest integer side length whose d-th power fits in q. -/
def radius (d q : ℕ) := Nat.findGreatest (fun n => n^d ≤ q) q

theorem radius_pow {d q : ℕ} (hd : 0 < d) : (radius d q)^d ≤ q :=
  Nat.findGreatest_spec (P := fun n => n^d ≤ q) (Nat.zero_le q) (by simp [hd.ne'])

theorem radius_pos {d q : ℕ} (hq : 0 < q) : 1 ≤ radius d q :=
  Nat.le_findGreatest (P := fun n => n^d ≤ q) hq (by simpa using (show 1 ≤ q from hq))

theorem lt_succ_radius_pow {d q : ℕ} (hd : 0 < d) : q < (radius d q+1)^d := by
  by_contra! he
  have hle : radius d q+1 ≤ q := (le_self_pow₀ (by omega : 1 ≤ radius d q+1) hd.ne').trans he
  have h := Nat.le_findGreatest (P := fun n => n^d ≤ q) hle he
  change radius d q + 1 ≤ radius d q at h
  omega

/-- Two vectors in the positive box have the same value modulo q. Subtract them
to obtain a nonzero vector in the centered box. -/
theorem short_vector {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (r : ℕ) :
    ∃ b : Fin d → ℤ, b ≠ 0 ∧ (∀ i, (b i).natAbs ≤ radius d q) ∧
      (∑ i, (b i : ZMod q) * (r : ZMod q)^i.val) = 0 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let t := radius d q
  let E (u : Fin d → Fin (t+1)) := ∑ i, ((u i).val : ZMod q) * (r : ZMod q)^i.val
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin d → Fin (t+1)) := by
    simpa [Fintype.card_pi_const, ZMod.card, t] using lt_succ_radius_pow (q:=q) hd
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt E hcard
  let b (i : Fin d) : ℤ := ((u i).val : ℤ) - (v i).val
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hb
    apply huv
    funext i
    apply Fin.ext
    have h := congrFun hb i
    change ((u i).val : ℤ) - (v i).val = 0 at h
    omega
  · intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    change (((u i).val : ℤ) - (v i).val).natAbs ≤ t
    omega
  · change (∑ i, ((((u i).val : ℤ) - (v i).val : ℤ) : ZMod q) * _) = 0
    simpa only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero] using he

end OMA.Box975
end

section
/- Small representatives for all residue classes in the polynomial evaluation lattice. -/


namespace OMA.ShortRep976

open Finset Polynomial
open OMA.Companion975

/-- Round in a rational basis to land in its fundamental parallelotope. -/
theorem round {d B : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (nonsing : A.det ≠ 0)
    (small : ∀ i j, (A i j).natAbs ≤ B) (v : Fin d → ℤ) :
    ∃ c : Fin d → ℤ, ∀ i, (v i - ∑ j, A i j * c j).natAbs ≤ d*B := by
  classical
  let M : Matrix (Fin d) (Fin d) ℚ := A.map (Int.castRingHom ℚ)
  have hdet : M.det ≠ 0 := by
    rw [show M.det = (A.det : ℚ) from ((Int.castRingHom ℚ).map_det A).symm]
    exact_mod_cast nonsing
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
  obtain ⟨q,hq⟩ := hs (fun i => (v i : ℚ))
  let c (i : Fin d) : ℤ := ⌊q i⌋
  refine ⟨c,fun i => ?_⟩
  have he : ((v i - ∑ j, A i j * c j : ℤ) : ℚ) =
      ∑ j, (A i j : ℚ) * (q j - (c j : ℚ)) := by
    have eq := congrFun hq i
    change ∑ j, (A i j : ℚ) * q j = _ at eq
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,mul_sub,Finset.sum_sub_distrib,eq]
  have bound : |((v i - ∑ j, A i j * c j : ℤ) : ℚ)| ≤ (d : ℚ)*B := calc
    _ = |∑ j, (A i j : ℚ) * (q j - (c j : ℚ))| := congrArg abs he
    _ ≤ ∑ j, |(A i j : ℚ) * (q j - (c j : ℚ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (B : ℚ) := by
      apply sum_le_sum
      intro j _
      have le : (c j : ℚ) ≤ q j := Int.floor_le _
      have lt : q j < (c j : ℚ)+1 := Int.lt_floor_add_one _
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr le)]
      calc
        _ ≤ |(A i j : ℚ)| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ B := by
          rw [mul_one, ← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast small i j
    _ = _ := by simp
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at bound
  exact_mod_cast bound

theorem representatives (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (_ : 0 < q) (r : ZMod q),
      f.eval₂ (Int.castRingHom _) r = 0 → ∀ u : ZMod q,
      ∃ w : Fin f.natDegree → ℤ, (∀ i, (w i).natAbs ≤ C * Box975.radius f.natDegree q) ∧
        vEval r w = u := by
  classical
  let d := f.natDegree
  let K := OMA.Companion975.stepSize f ^ d
  have hstep : 0 < OMA.Companion975.stepSize f := by unfold OMA.Companion975.stepSize; omega
  have hk : 0 < K := pow_pos hstep _
  refine ⟨d*K,Nat.mul_pos hd hk,?_⟩
  intro q hq r hr u
  let : NeZero q := ⟨hq.ne'⟩
  let t := Box975.radius d q
  obtain ⟨b,hb,bnd,zero⟩ := Box975.short_vector hd hq r.val
  have bzero : vEval r b = 0 := by simpa only [vEval,ZMod.natCast_zmod_val] using zero
  let A := matrix f b
  have hbnd (i j : Fin d) : (A i j).natAbs ≤ K*t :=
    (OMA.Companion975.iterate_bound f t b bnd j.val i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hstep j.isLt.le))
  have colzero (j : Fin d) : vEval r (A.col j) = 0 := by
    change vEval r ((T f)^[j.val] b) = 0
    rw [eval_iterate f r hr,bzero,mul_zero]
  let j₀ : Fin d := ⟨0,hd⟩
  let v (i : Fin d) : ℤ := if j₀ = i then u.val else 0
  have val : vEval r v = u := by simp [vEval,v,ite_mul,j₀]
  obtain ⟨c,roundBound⟩ := round A (det_ne_zero f hf hd.ne' b hb) hbnd v
  let w (i : Fin d) := v i - ∑ j, A i j*c j
  refine ⟨w,fun i => (roundBound i).trans_eq (Nat.mul_assoc ..).symm,?_⟩
  have hz : (∑ i, ∑ j, (c j : ZMod q) * ((A i j : ZMod q)*r^i.val)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ j, (c j : ZMod q)*vEval r (A.col j))=0
    simp [colzero]
  unfold vEval at val ⊢
  simp only [w,Int.cast_sub,Int.cast_sum,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [val,sub_eq_self]
  simpa only [mul_left_comm,mul_assoc,mul_comm] using hz

end OMA.ShortRep976
end

section
/- A centered box small enough to survive every residue-dependent shift gives
a lower bound on the number of coefficient vectors evaluating to zero. -/

namespace OMA.Occupancy976
open Finset Polynomial OMA.Companion975

/-- Integer coefficients chosen independently from `1,…,t`. -/
noncomputable def box (d t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Icc 1 (t : ℤ))

@[simp] theorem mem_box {d t : ℕ} {v : Fin d → ℤ} :
    v ∈ box d t ↔ ∀ i, 1 ≤ v i ∧ v i ≤ (t : ℤ) := by
  simp only [box,Fintype.mem_piFinset,mem_Icc]

@[simp] theorem card_box (d t : ℕ) : (box d t).card = t^d := by
  simp [box,Fintype.card_piFinset,Int.card_Icc]

theorem nonzero {d t : ℕ} (hd : 0 < d) {v : Fin d → ℤ} (hv : v ∈ box d t) : v ≠ 0 := by
  rintro rfl
  have h := ((mem_box.mp hv) ⟨0,hd⟩).1
  simp at h

/-- The interior box embeds in the zero fiber times the residue ring. -/
theorem shaved {d q : ℕ} (hq : 0 < q) (r : ZMod q) (R t : ℕ)
    (rep : ∀ u : ZMod q, ∃ w : Fin d → ℤ, (∀ i, (w i).natAbs ≤ R) ∧ vEval r w=u) :
    (t-2*R)^d ≤ q*((box d t).filter (fun v => vEval r v=0)).card := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  choose w bound right using rep
  let mid (v : Fin d → ℤ) (i : Fin d) := v i + R
  let res (v : Fin d → ℤ) := vEval r (mid v)
  let adjust (v : Fin d → ℤ) (i : Fin d) := mid v i - w (res v) i
  let target := (box d t).filter (fun v => vEval r v=0)
  have embed : (box d (t-2*R)).card ≤ ((univ : Finset (ZMod q)) ×ˢ target).card := by
    apply card_le_card_of_injOn (fun v => (res v,adjust v))
    · intro v hv
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_box.mpr ?_,?_⟩⟩
      · intro i
        obtain ⟨vlo,vhi⟩ := mem_box.mp hv i
        have b := bound (res v) i
        change 1 ≤ v i + (R:ℤ) - w (res v) i ∧ v i + (R:ℤ) - w (res v) i ≤ (t:ℤ)
        omega
      · simp only [adjust,vEval,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
        change res v - vEval r (w (res v)) = 0
        rw [right,sub_self]
    · intro v _ u _ eq
      have e := congrArg Prod.fst eq
      change res v = res u at e
      have h := congrArg Prod.snd eq
      ext i
      have eqi := congrFun h i
      change v i+R-w (res v) i = u i+R-w (res u) i at eqi
      rw [e] at eqi
      omega
  simpa [target,card_product,ZMod.card] using embed

/-- Bernoulli's inequality bounds the loss of at most `2R` layers in each dimension. -/
private theorem boundary {d t R : ℕ} (hd : 0 < d) (ht : 0 < t) :
    1 - (2*d:ℝ)*R/t ≤ (((t-2*R:ℕ):ℝ)/(t:ℝ))^d := by
  have tp : 0 < (t : ℝ) := by exact_mod_cast ht
  by_cases fits : 2*R ≤ t
  · rw [Nat.cast_sub fits,Nat.cast_mul,Nat.cast_ofNat]
    have le : (2:ℝ)*R/t ≤ 1 := (div_le_iff₀ tp).mpr (by exact_mod_cast (by simpa using fits : 2*R ≤ 1*t))
    have b := one_add_mul_le_pow (a := -((2:ℝ)*R/t)) (by linarith : -2 ≤ -((2:ℝ)*R/t)) d
    calc
      _ = 1 + (d:ℝ) * -(2*(R:ℝ)/t) := by ring
      _ ≤ _ := b
      _ = _ := by rw [sub_div,div_self tp.ne']; rfl
  · have hover : (t:ℝ) ≤ 2*R := by exact_mod_cast (by omega : t ≤ 2*R)
    have big : (t:ℝ) ≤ (2*(d:ℝ))*R := by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show (0:ℝ) ≤ R by positivity)]
    exact (sub_nonpos.mpr ((le_div_iff₀ tp).mpr (by simpa using big))).trans (by positivity)

theorem fiber_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (_ : 0 < q) (r : ZMod q),
      f.eval₂ (Int.castRingHom _) r = 0 → ∀ t : ℕ, 0 < t →
      (1 - (C : ℝ)*Box975.radius f.natDegree q/t)/q ≤
        (((box f.natDegree t).filter (fun v => vEval r v=0)).card : ℝ)/(t:ℝ)^f.natDegree := by
  obtain ⟨K,hK,represent⟩ := ShortRep976.representatives f hf hd
  let d := f.natDegree
  refine ⟨2*d*K,by dsimp [d]; positivity,?_⟩
  intro q hq r hr t ht
  let R := K * Box975.radius d q
  let count := ((box d t).filter (fun v => vEval r v=0)).card
  have card : (((t-2*R:ℕ):ℝ))^d ≤ (q:ℝ)*count := by
    exact_mod_cast shaved hq r R t (represent q hq r hr)
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have tr : (0:ℝ)<t := by exact_mod_cast ht
  have h := boundary (R:=R) hd ht
  rw [div_pow] at h
  change (1 - ((2*d*K:ℕ):ℝ)*Box975.radius d q/t)/q ≤ (count:ℝ)/t^d
  apply (div_le_iff₀ qr).mpr
  calc
    _ = 1 - (2*(d:ℝ))*(R:ℝ)/t := by simp [R]; ring
    _ ≤ _ := h
    _ ≤ _ := by rw [div_mul_eq_mul_div, mul_comm (count:ℝ) (q:ℝ)]; exact div_le_div_of_nonneg_right card (by positivity)

end OMA.Occupancy976
end

section
namespace OMA.RootsEuler975

open Polynomial

noncomputable def rho (f : ℤ[X]) : ArithmeticFunction ℝ :=
  ⟨fun n => (Nat.count (fun r : ℕ => (n:ℤ) ∣ f.eval (r:ℤ)) n : ℝ), by simp⟩

@[simp] theorem rho_apply (f : ℤ[X]) (n : ℕ) : rho f n =
    (Nat.count (fun r : ℕ => (n:ℤ) ∣ f.eval (r:ℤ)) n : ℝ) := rfl

private abbrev Root (f : ℤ[X]) (n : ℕ) :=
  {x : ZMod n // (f.map (Int.castRingHom (ZMod n))).IsRoot x}

theorem prime_le_degree (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (good : (f.leadingCoeff : ZMod p) ≠ 0) : rho f p ≤ f.natDegree := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  have nz : F ≠ 0 := by
    intro h
    apply good
    simpa only [F,coeff_map,coeff_natDegree,Int.coe_castRingHom,coeff_zero] using
      congrArg (fun q : (ZMod p)[X] => q.coeff f.natDegree) h
  have e : Root f p ≃ ↥F.roots.toFinset :=
    Equiv.subtypeEquivRight fun x => by simp [F,mem_roots nz]
  rw [rho_apply,Field975.root_count]
  have card : Nat.card (Root f p) ≤ f.natDegree := calc
    _ = Nat.card ↥F.roots.toFinset := Nat.card_congr e
    _ = F.roots.toFinset.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := f.card_roots_map_le_natDegree
  exact_mod_cast card

theorem prime_le_degree_of_not_dvd (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (h : ¬ (p:ℤ) ∣ f.leadingCoeff) : rho f p ≤ f.natDegree :=
  prime_le_degree f p hp fun he => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)

end OMA.RootsEuler975
end

section
/- Charge all simultaneous polynomial-root incidences to a single integer
determinant by summing its prime factorization. -/
namespace OMA.Budget976
open Finset Real Polynomial OMA.Companion975
open scoped Classical

def rows (f : ℤ[X]) (p : ℕ) : Finset ℕ :=
  (range p).filter fun r => (p:ℤ) ∣ f.eval (r:ℤ)

def zeros (f : ℤ[X]) (p : ℕ) (v : Fin f.natDegree → ℤ) : Finset ℕ :=
  (rows f p).filter fun r => vEval (r:ZMod p) v = 0

theorem rows_count (f : ℤ[X]) (p : ℕ) : ((rows f p).card:ℝ) = OMA.RootsEuler975.rho f p := by
  rw [OMA.RootsEuler975.rho_apply,Nat.count_eq_card_filter_range]; rfl

theorem zeros_dvd (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (hdp : f.natDegree ≤ p)
    (hlc : (f.leadingCoeff:ZMod p) ≠ 0) (v : Fin f.natDegree → ℤ) :
    p^(zeros f p v).card ∣ (matrix f v).det.natAbs := by
  apply OMA.Charge976.root_charge hp hdp
  · exact (filter_subset ..).trans (filter_subset ..)
  · apply (card_le_card (show zeros f p v ⊆ rows f p from filter_subset ..)).trans
    have h := OMA.RootsEuler975.prime_le_degree f p hp hlc
    rw [←rows_count] at h
    exact_mod_cast h
  · intro r hr j
    obtain ⟨hm,hz⟩ := mem_filter.mp hr
    exact columns_divisible f p r v (mem_filter.mp hm).2 hz j

theorem factor_sum {D : ℕ} (hne : D ≠ 0) (G : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ p ∈ G, p.Prime) (hdiv : ∀ p ∈ G, p^(k p) ∣ D) :
    ∑ p ∈ G, (k p:ℝ)*log p ≤ log D := by
  classical
  let F (p : ℕ) : ℝ := D.factorization p * log p
  have h : ∀ p ∈ G, (k p:ℝ) * log p ≤ F p := by
    intro p hpg
    have e := ((hp p hpg).pow_dvd_iff_le_factorization hne).mp (hdiv p hpg)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (log_natCast_nonneg _)
  apply (sum_le_sum h).trans
  rw [log_nat_eq_sum_factorization]
  change ∑ p ∈ G, F p ≤ ∑ p ∈ D.factorization.support, F p
  calc
    _ ≤ ∑ p ∈ G ∪ D.factorization.support, F p :=
      sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro p _ hp
      simp [F,Finsupp.notMem_support_iff.mp hp]

theorem budget {f : ℤ[X]} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Finset ℕ),
    (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff:ZMod p) ≠ 0) →
    ∀ t : ℕ, 0 < t → ∀ v ∈ OMA.Occupancy976.box f.natDegree t,
      (∑ p ∈ G, ((zeros f p v).card:ℝ)*log p) ≤ log (K * t^f.natDegree : ℕ) := by
  obtain ⟨K,bound⟩ := determinant_bound f
  refine ⟨K+1,by omega,?_⟩
  intro G hG t ht v hv
  have hdet := det_ne_zero f hf hd.ne' v (OMA.Occupancy976.nonzero hd hv)
  have h0 : 0 < (matrix f v).det.natAbs := Int.natAbs_pos.mpr hdet
  have E := factor_sum h0.ne' G (fun p => (zeros f p v).card)
    (fun p hp => (hG p hp).1) (fun p hp =>
      zeros_dvd f p (hG p hp).1 (hG p hp).2.1 (hG p hp).2.2 v)
  have hD := bound t v (fun i => by
    have e := OMA.Occupancy976.mem_box.mp hv i
    omega)
  apply E.trans (log_le_log (by exact_mod_cast h0) ?_)
  exact_mod_cast hD.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

end OMA.Budget976
end

section
/- Average the norm determinant over a box to bound the weighted number
of roots modulo primes, retaining the additive boundary error. -/
namespace OMA.Average976
open Finset Real Polynomial OMA.Companion975 OMA.Occupancy976 OMA.Budget976
open scoped Classical

theorem switch (f : ℤ[X]) (p : ℕ) (V : Finset (Fin f.natDegree → ℤ)) :
    (∑ r ∈ rows f p, ((V.filter fun v => vEval (r:ZMod p) v=0).card:ℝ)) =
    ∑ v ∈ V, ((zeros f p v).card:ℝ) := by
  classical
  simp only [zeros,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]

theorem averaged (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C K : ℕ, 0 < K ∧ ∀ G : Finset ℕ,
    (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff:ZMod p) ≠ 0) →
    ∀ t : ℕ, 0 < t → (∑ p ∈ G, OMA.RootsEuler975.rho f p*(log p/p)*
      (1-(C:ℝ)*OMA.Box975.radius f.natDegree p/t)) ≤ log (K*t^f.natDegree : ℕ) := by
  obtain ⟨K,hK,upper⟩ := budget hf hd
  obtain ⟨C,_,occ⟩ := fiber_lower f hf hd
  refine ⟨C,K,hK,?_⟩
  intro G hG t ht
  let V := box f.natDegree t
  let T := (t:ℝ)^f.natDegree
  have hT : 0 < T := by dsimp [T]; positivity
  have mass : (V.card : ℝ) = T := by simp [V,T]
  let loss (p : ℕ) := 1-(C:ℝ)*OMA.Box975.radius f.natDegree p/t
  have one (p : ℕ) (hp : p∈G) : OMA.RootsEuler975.rho f p*(log p/p)*loss p ≤
      ∑ v ∈ V, ((zeros f p v).card:ℝ)*log p/T := by
    have pp := (hG p hp).1
    have corr (r : ℕ) (hr : r ∈ rows f p) :
        loss p/p ≤ ((V.filter fun v => vEval (r:ZMod p) v=0).card:ℝ)/T := by
      have e := Polynomial.eval₂_at_apply (p:=f) (Int.castRingHom (ZMod p)) (r:ℤ)
      have he := e.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (mem_filter.mp hr).2)
      apply occ p pp.pos (r:ZMod p) _ t ht
      simpa only [Int.coe_castRingHom,Int.cast_natCast] using he
    have combined := sum_le_sum (s:=rows f p) corr
    simp only [sum_const,nsmul_eq_mul,←Finset.sum_div] at combined
    rw [switch] at combined
    have mul := mul_le_mul_of_nonneg_right combined (log_natCast_nonneg p)
    rw [←rows_count,←Finset.sum_div,←Finset.sum_mul]
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using mul
  calc
    _ ≤ ∑ p ∈ G, ∑ v ∈ V, ((zeros f p v).card:ℝ)*log p/T := sum_le_sum one
    _ = ∑ v ∈ V, (∑ p ∈ G, ((zeros f p v).card:ℝ)*log p)/T := by
      rw [sum_comm]; simp only [sum_div]
    _ ≤ ∑ _v ∈ V, log (K*t^f.natDegree:ℕ)/T := sum_le_sum (fun v hv =>
      div_le_div_of_nonneg_right (upper G hG t ht v hv) hT.le)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mass]; field_simp

end OMA.Average976
end

section
/- A weighted form of the elementary Chebyshev bound by splitting at half the
current scale. The constant is finite for every strictly positive exponent. -/

open Finset
namespace OMA.Weighted976

theorem estimate (s : ℝ) (hs : 0<s) (hs' : s≤1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (∑ p ∈ n.primesLE, Real.log p * (p:ℝ)^(s-1)) ≤ A*(n:ℝ)^s := by
  let A := 2*Real.log 4/((2:ℝ)^s-1)
  have hs2 : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  have hh : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hA : A+2*Real.log 4 = A*2^s := by
    have e : A*((2:ℝ)^s-1) = 2*Real.log 4 := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨A,hh,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hs.ne']
    let P := n.primesLE
    let Q := (n/2).primesLE
    have QP : Q ⊆ P := Nat.primesLE_mono (Nat.div_le_self n 2)
    let x := (n:ℝ)/2
    have xpos : 0 < x := by dsimp [x]; positivity
    have hd : ((n/2:ℕ):ℝ) ≤ x := by simpa [x] using (Nat.cast_div_le (m:=n) (n:=2) (α:=ℝ))
    have low : (∑ p ∈ Q,Real.log p*(p:ℝ)^(s-1)) ≤ A*x^s :=
      (ih (n/2) (Nat.div_lt_self hn (by decide))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hs.le) hh)
    have interval (p : ℕ) (hp : p∈P\Q) : x ≤ p := by
      obtain ⟨hP,hQ⟩ := mem_sdiff.mp hp
      have pp := Nat.prime_of_mem_primesLE hP
      have h : n/2 < p := lt_of_not_ge (fun hz => hQ (Nat.mem_primesLE.mpr ⟨hz,pp⟩))
      dsimp [x]
      apply (div_le_iff₀ (by norm_num)).mpr
      exact_mod_cast (show n ≤ p*2 by omega)
    have w (p : ℕ) (hp : p∈P\Q) : Real.log p*(p:ℝ)^(s-1) ≤ Real.log p*x^(s-1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xpos (interval p hp) (by linarith))
        (Real.log_natCast_nonneg _)
    have θ : (∑ p ∈ P\Q,Real.log p) ≤ Real.log 4*n := by
      refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=P) (t:=Q))
        (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
      rw [show P=n.primesLE from rfl,←Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)
    have nx : (n:ℝ) = 2*x := by dsimp [x]; ring
    have up : (∑ p ∈ P\Q,Real.log p*(p:ℝ)^(s-1)) ≤ 2*Real.log 4*x^s := by
      refine (sum_le_sum w).trans ?_
      rw [←sum_mul]
      refine (mul_le_mul_of_nonneg_right θ (Real.rpow_nonneg xpos.le _)).trans ?_
      apply le_of_eq
      rw [nx,Real.rpow_sub_one xpos.ne']
      field_simp
    change (∑ p ∈ P,_) ≤ _
    rw [←sum_sdiff QP,nx,Real.mul_rpow (by norm_num) xpos.le,←mul_assoc,←hA,add_mul]
    linarith

end OMA.Weighted976

namespace OMA.Weighted976

theorem radius (d : ℕ) (hd : 0<d) (r : ℕ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hr : ∀ p : ℕ, p.Prime → r p ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∑ p ∈ n.primesLE,r p*(Real.log p/(p:ℝ))*OMA.Box975.radius d p) ≤
        K*(n:ℝ)^(1/(d:ℝ)) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  obtain ⟨A,hA,est⟩ := estimate (1/(d:ℝ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hd) dp.le)
  refine ⟨U*A,mul_nonneg hU hA,fun n => ?_⟩
  have each (p : ℕ) (hp : p∈n.primesLE) :
      r p*(Real.log p/(p:ℝ))*Box975.radius d p ≤
        U*(Real.log p*(p:ℝ)^(1/(d:ℝ)-1)) := by
    have pp := Nat.prime_of_mem_primesLE hp
    have ppos : (0:ℝ)<p := by exact_mod_cast pp.pos
    have R : (Box975.radius d p:ℝ) ≤ (p:ℝ)^(1/(d:ℝ)) := by
      rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) ppos.le dp,Real.rpow_natCast]
      exact_mod_cast Box975.radius_pow (q:=p) hd
    rw [Real.rpow_sub_one ppos.ne']
    calc _ ≤ (U*(Real.log p/p))*(p:ℝ)^(1/(d:ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hr p pp) (by positivity)) R
            (by positivity) (by positivity)
         _ = _ := by ring
  calc _ ≤ _ := sum_le_sum each
       _ = U*(∑ p ∈ n.primesLE,Real.log p*(p:ℝ)^(1/(d:ℝ)-1)) := by rw [mul_sum]
       _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (est n) hU

end OMA.Weighted976
end

section
/- Sum the loss from the boundary of the coefficient box at the scale
`1 + floor(n^(1/d))`. Its total contribution is bounded independently of n. -/

namespace OMA.Scalar976
open Finset Real

theorem mertens (d C K : ℕ) (hd : 0 < d) (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ G ⊆ n.primesLE, ∀ ρ : ℕ → ℝ,
      (∀ p ∈ G, ρ p ≤ d) →
      (∀ t : ℕ, 0 < t →
        ∑ p ∈ G, ρ p*(log p/(p:ℝ))*(1-(C:ℝ)*Box975.radius d p/t) ≤ log (K*t^d : ℕ)) →
      ∑ p ∈ G, ρ p*(log p/(p:ℝ)) ≤ log n + B := by
  obtain ⟨A,hA,weight⟩ := Weighted976.radius d hd (fun _ => (d:ℝ)) d
    (by positivity) (fun _ _ => le_rfl)
  let L := K*2^d
  have lp : 0 < L := Nat.mul_pos hK (by positivity)
  refine ⟨log (L:ℝ)+(C:ℝ)*A,add_nonneg (Real.log_natCast_nonneg _) (by positivity),?_⟩
  intro n hn G sub ρ rh avg
  let R := Box975.radius d n
  let t := R+1
  have tp : 0 < t := Nat.succ_pos _
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have rootle : (n:ℝ)^(1/(d:ℝ)) ≤ t := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by positivity) tr.le dp,Real.rpow_natCast]
    exact_mod_cast (Box975.lt_succ_radius_pow (q:=n) hd).le
  let w (p : ℕ) := ρ p * (log p/(p:ℝ))
  have hpartial : (∑ p ∈ G, w p*Box975.radius d p) ≤ A*t := calc
    _ ≤ ∑ p ∈ G, (d:ℝ)*(log p/(p:ℝ))*Box975.radius d p := by
      apply sum_le_sum
      exact fun p hp => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rh p hp)
        (by positivity)) (by positivity)
    _ ≤ ∑ p ∈ n.primesLE, (d:ℝ)*(log p/(p:ℝ))*Box975.radius d p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)
    _ ≤ _ := (weight n).trans (mul_le_mul_of_nonneg_left rootle hA)
  have err : (∑ p ∈ G, w p*Box975.radius d p) * ((C:ℝ)/t) ≤ C*A := by
    exact (mul_le_mul_of_nonneg_right hpartial (by positivity : 0 ≤ (C:ℝ)/t)).trans_eq
      (by field_simp)
  have logBound : log (K*t^d : ℕ) ≤ log n + log (L:ℝ) := by
    have rpos : 1 ≤ R := Box975.radius_pos hn
    have sz : t ≤ 2*R := by dsimp only [t]; omega
    have sq : t^d ≤ 2^d*n :=
      (Nat.pow_le_pow_left sz d).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Box975.radius_pow hd))
    have kl : K*t^d ≤ L*n := (Nat.mul_le_mul_left K sq).trans_eq (Nat.mul_assoc ..).symm
    have H := Real.log_le_log (by exact_mod_cast Nat.mul_pos hK (pow_pos tp d) : 0 < ((K*t^d : ℕ):ℝ)) (by exact_mod_cast kl : ((K*t^d:ℕ):ℝ) ≤ (L*n:ℕ))
    simpa [Nat.cast_mul,Real.log_mul (by exact_mod_cast lp.ne' : (L:ℝ) ≠ 0)
        (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),add_comm] using H
  have split : (∑ p ∈ G, w p*(1-(C:ℝ)*Box975.radius d p/t)) =
      (∑ p ∈ G, w p) - (∑ p ∈ G,w p*Box975.radius d p)*((C:ℝ)/t) := by
    rw [sum_mul, ←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have bound := avg t tp
  change (∑ p ∈ G, w p*(1-(C:ℝ)*Box975.radius d p/t)) ≤ _ at bound
  rw [split] at bound
  change ∑ p ∈ G, w p ≤ _
  linarith

end OMA.Scalar976
end

section
/- The finitely many small primes and primes dividing the leading coefficient
contribute a fixed amount to the logarithmic root sum. -/

open Finset Filter Polynomial Real OMA.RootsEuler975
namespace OMA.Sharp976

theorem close (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    (averaged : ∃ C K : ℕ, 0 < K ∧ ∀ G : Finset ℕ,
      (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff : ZMod p) ≠ 0) →
      ∀ t : ℕ, 0 < t → (∑ p ∈ G, rho f p*(log p/p)*(1-(C:ℝ)*Box975.radius f.natDegree p/t)) ≤
        log (K*t^f.natDegree : ℕ)) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ∑ p ∈ n.primesLE, rho f p*(log p/(p:ℝ)) ≤ log n + A := by
  classical
  obtain ⟨C,K,hK,avg⟩ := averaged
  obtain ⟨B,_,est⟩ := Scalar976.mertens f.natDegree C K hd hK
  let S := range f.natDegree ∪ f.leadingCoeff.natAbs.primeFactors
  let w (p : ℕ) := rho f p*(log p/(p:ℝ))
  refine ⟨B + ∑ p ∈ S,w p,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let G := n.primesLE \ S
  have good (p : ℕ) (hp : p ∈ G) : p.Prime ∧ f.natDegree ≤ p ∧
      (f.leadingCoeff : ZMod p) ≠ 0 := by
    obtain ⟨mem,ns⟩ := mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primesLE mem
    obtain ⟨big,bad⟩ := not_or.mp (fun h => ns (mem_union.mpr h))
    refine ⟨prime,by simpa using big,fun h => bad ?_⟩
    apply Nat.mem_primeFactors.mpr
    exact ⟨prime,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h),
      Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)⟩
  have gBound : (∑ p ∈ G, w p) ≤ log n + B := est n hn G sdiff_subset (rho f)
    (fun p hp => prime_le_degree f p (good p hp).1 (good p hp).2.2) (avg G good)
  have subset : n.primesLE \ G ⊆ S := by
    intro p hp
    obtain ⟨h,hg⟩ := mem_sdiff.mp hp
    exact Classical.byContradiction (fun ns => hg (mem_sdiff.mpr ⟨h,ns⟩))
  have extra : (∑ p ∈ n.primesLE \ G, w p) ≤ ∑ p ∈ S,w p :=
    sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => by dsimp [w,rho_apply]; positivity)
  change (∑ p ∈ n.primesLE,w p) ≤ _
  rw [← sum_sdiff (s₁:=G) (s₂:=n.primesLE) sdiff_subset]
  linarith

end OMA.Sharp976
end
/-
## Sharp Root-Weighted Mertens Lower Bound

We prove `log N - C ≤ ∑_{p ≤ N} ρ_f(p) log p / p` by averaging `log (absNorm (span {toInt θ v}))`
over the integer box `[1, t]^d` in two ways:
1. Fixing `v₁, …, v_{d-1}` and varying `v₀ ∈ [1, t]`, `Algebra.norm_eq_prod_embeddings` gives
   a product of `d` linear factors `|v₀ + σ(β)|`, yielding `≥ t^d (d log t - C₁)`.
2. Factoring `span {toInt θ v}` into prime ideals of `𝓞 K` and bounding the box occupancy of
   every prime-power ideal `P^k` uniformly via pigeonhole + companion-matrix rounding + dual
   shaved injection gives `≤ t^d (∑_{p ≤ K t^d} ρ_f(p) log p / p + C₂)`.
-/

section
namespace OMA.MertensLower976

open Finset Filter Polynomial Real NumberField Ideal
open scoped NumberField Classical

/-- For any real `r`, at most two integers satisfy `|k - r| < 1`. -/
lemma card_filter_abs_lt_one_le_two (t : ℕ) (r : ℝ) :
    ((Icc 1 (t : ℤ)).filter (fun k : ℤ => |(k : ℝ) - r| < 1)).card ≤ 2 := by
  have hsub : (Icc 1 (t : ℤ)).filter (fun k : ℤ => |(k : ℝ) - r| < 1) ⊆ ({⌊r⌋, ⌊r⌋ + 1} : Finset ℤ) := by
    intro k hk
    have hlt := (mem_filter.mp hk).2
    rw [abs_lt] at hlt
    have hfl1 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    have hfl2 : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
    have h1 : (⌊r⌋ : ℝ) - 1 < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < (⌊r⌋ : ℝ) + 2 := by linarith
    have h1' : ⌊r⌋ - 1 < k := by exact_mod_cast h1
    have h2' : k < ⌊r⌋ + 2 := by exact_mod_cast h2
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans (card_le_two)

/-- Lower bound for `∑ k ∈ S, log |k - r|` when `S ⊆ ℤ` has all elements at distance `≥ 1` from `r`. -/
lemma sum_log_dist_ge_side_right (S : Finset ℤ) (r : ℝ)
    (hS : ∀ k ∈ S, r + 1 ≤ (k : ℝ)) :
    Real.log (S.card.factorial : ℝ) ≤ ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let e := S.orderIsoOfFin rfl
  have hsum : ∑ k ∈ S, Real.log |(k : ℝ) - r| = ∑ i : Fin S.card, Real.log |(((e i : S) : ℤ) : ℝ) - r| := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hfac : Real.log (S.card.factorial : ℝ) = ∑ i : Fin S.card, Real.log ((i.val + 1 : ℕ) : ℝ) := by
    rw [← Real.log_prod (fun i _ => by positivity), ← Nat.cast_prod]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun j => j + 1)]
    have : ∏ j ∈ range S.card, (j + 1) = S.card.factorial := by
      induction S.card with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    exact_mod_cast this.symm
  rw [hfac]
  apply Finset.sum_le_sum
  intro i _
  have hcard_pos : 0 < S.card := Nat.zero_lt_of_lt i.isLt
  have hmem0 : ((e ⟨0, hcard_pos⟩ : S) : ℤ) ∈ S := (e ⟨0, hcard_pos⟩).2
  have hstep_gen : ∀ (n : ℕ) (hn : n < S.card),
      ((e ⟨0, hcard_pos⟩ : S) : ℤ) + (n : ℤ) ≤ ((e ⟨n, hn⟩ : S) : ℤ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hn
      have hlt : ((e ⟨m, Nat.lt_of_succ_lt hn⟩ : S) : ℤ) < ((e ⟨m + 1, hn⟩ : S) : ℤ) :=
        e.strictMono (by simp [Fin.lt_def])
      have hprev := ihm (Nat.lt_of_succ_lt hn)
      push_cast
      omega
  have hstep : ((e ⟨0, hcard_pos⟩ : S) : ℤ) + (i.val : ℤ) ≤ ((e i : S) : ℤ) :=
    hstep_gen i.val i.isLt
  have hbase : r + 1 ≤ (((e ⟨0, hcard_pos⟩ : S) : ℤ) : ℝ) := hS _ hmem0
  have hdist : ((i.val + 1 : ℕ) : ℝ) ≤ (((e i : S) : ℤ) : ℝ) - r := by
    have hstepR : (((e ⟨0, hcard_pos⟩ : S) : ℤ) : ℝ) + (i.val : ℝ) ≤ (((e i : S) : ℤ) : ℝ) := by
      exact_mod_cast hstep
    push_cast
    linarith
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by linarith)]
  exact hdist

lemma sum_log_dist_ge_side_left (S : Finset ℤ) (r : ℝ)
    (hS : ∀ k ∈ S, (k : ℝ) ≤ r - 1) :
    Real.log (S.card.factorial : ℝ) ≤ ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let S' := S.image Neg.neg
  have hcard : S'.card = S.card := card_image_of_injective S neg_injective
  have h1 := sum_log_dist_ge_side_right S' (-r) (by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    have := hS m hm
    push_cast; linarith)
  rw [hcard, Finset.sum_image (fun _ _ _ _ h => neg_injective h)] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  congr 1
  push_cast
  rw [← abs_neg]
  congr 1; ring

/-- Convexity inequality `a log a + b log b ≥ (a + b) log ((a + b) / 2)`. -/
lemma mul_log_add_mul_log_ge (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) / 2) ≤
      (a : ℝ) * Real.log (a : ℝ) + (b : ℝ) * Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_add, Nat.cast_zero, zero_mul, Real.log_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      have hlog : Real.log ((b : ℝ) / 2) ≤ Real.log (b : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
  · by_cases hb : b = 0
    · subst hb; simp only [add_zero, Nat.cast_zero, zero_mul, Real.log_zero]
      have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hlog : Real.log ((a : ℝ) / 2) ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
    · have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      set m : ℝ := ((a + b : ℕ) : ℝ) / 2
      have hm0 : 0 < m := by dsimp [m]; push_cast; linarith
      have hineq (x : ℝ) (hx : 0 < x) : x - m ≤ x * (Real.log x - Real.log m) := by
        have h1 : 1 - m / x ≤ Real.log (x / m) := by
          have := Real.add_one_le_exp (m / x - 1)
          have h2 : m / x ≤ Real.exp (m / x - 1) := by linarith
          have h3 := Real.log_le_log (by positivity) h2
          rw [Real.log_exp, Real.log_div hm0.ne' hx.ne'] at h3
          rw [Real.log_div hx.ne' hm0.ne']
          linarith
        rw [Real.log_div hx.ne' hm0.ne'] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hx.le
        have hxne : x ≠ 0 := hx.ne'
        field_simp at hmul
        linarith
      have hA := hineq (a : ℝ) ha0
      have hB := hineq (b : ℝ) hb0
      have hsum : (a : ℝ) + (b : ℝ) = 2 * m := by dsimp [m]; push_cast; ring
      have hcast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; rfl
      rw [hcast]
      linarith

/-- Lower bound for `∑ k ∈ S, log |k - r|` for a large subset `S ⊆ [1, t]` avoiding `(r - 1, r + 1)`. -/
lemma sum_log_dist_ge (t d : ℕ) (hd : 1 ≤ d) (ht : 4 * d + 2 ≤ t) (r : ℝ)
    (S : Finset ℤ) (hle : S.card ≤ t) (hcard : t ≤ S.card + 2 * d)
    (hS : ∀ k ∈ S, 1 ≤ |(k : ℝ) - r|) :
    (t : ℝ) * Real.log (t : ℝ) - (2 * (d : ℝ) + Real.log 4 + 1) * (t : ℝ) ≤
      ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let S₁ := S.filter (fun k : ℤ => (k : ℝ) < r)
  let S₂ := S.filter (fun k : ℤ => ¬ (k : ℝ) < r)
  have hsplit : ∑ k ∈ S, Real.log |(k : ℝ) - r| =
      ∑ k ∈ S₁, Real.log |(k : ℝ) - r| + ∑ k ∈ S₂, Real.log |(k : ℝ) - r| :=
    (Finset.sum_filter_add_sum_filter_not S (fun k : ℤ => (k : ℝ) < r) _).symm
  have hcard_eq : S₁.card + S₂.card = S.card :=
    S.card_filter_add_card_filter_not (fun k : ℤ => (k : ℝ) < r)
  have hL := sum_log_dist_ge_side_left S₁ r (fun k hk => by
    have hm := mem_filter.mp hk
    have h1 := hS k hm.1
    rw [abs_of_neg (by linarith [hm.2])] at h1
    linarith)
  have hR := sum_log_dist_ge_side_right S₂ r (fun k hk => by
    have hm := mem_filter.mp hk
    have h1 := hS k hm.1
    have hge : r ≤ (k : ℝ) := not_lt.mp hm.2
    rw [abs_of_nonneg (by linarith)] at h1
    linarith)
  have hf1 := OMA.Growth976.log_factorial_ge S₁.card
  have hf2 := OMA.Growth976.log_factorial_ge S₂.card
  have hconv := mul_log_add_mul_log_ge S₁.card S₂.card
  rw [hcard_eq] at hconv
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 4 ≤ t by omega)
  have ht_pos : (0 : ℝ) < t := by linarith
  have hS_ge : (t : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : t ≤ 2 * S.card := by omega
    have hR' : (t : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
    linarith
  have hS_pos : (0 : ℝ) < S.card := by linarith
  have hS_le : (S.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  have hsub : (t : ℝ) - 2 * (d : ℝ) ≤ (S.card : ℝ) := by
    have : (t : ℝ) ≤ (S.card : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog4 : Real.log ((t : ℝ) / 4) ≤ Real.log ((S.card : ℝ) / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog4_nn : 0 ≤ Real.log ((t : ℝ) / 4) := Real.log_nonneg (by linarith)
  have hlog_div : Real.log ((t : ℝ) / 4) = Real.log (t : ℝ) - Real.log 4 :=
    Real.log_div ht_pos.ne' (by norm_num)
  have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hS1S2 : (S₁.card : ℝ) + (S₂.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard_eq
  have hstep1 : ((t : ℝ) - 2 * (d : ℝ)) * Real.log ((t : ℝ) / 4) ≤ (S.card : ℝ) * Real.log ((S.card : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hsub hlog4_nn).trans (mul_le_mul_of_nonneg_left hlog4 hS_pos.le)
  rw [hlog_div] at hstep1
  nlinarith [mul_le_mul_of_nonneg_left hlogt_le_t (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity),
    mul_nonneg (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity) hlog4_pos]

/-- Integral normalization of an irreducible integer polynomial is irreducible over `ℤ`. -/
lemma irreducible_integralNormalization (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible f.integralNormalization :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (f.monic_integralNormalization hf.ne_zero).isPrimitive).mpr
    (OMA.Field975.irreducible_normalization f hf hd)

lemma natDegree_integralNormalization_eq (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    f.integralNormalization.natDegree = f.natDegree := by
  have hmon := f.monic_integralNormalization hf.ne_zero
  have hdegQ : (f.integralNormalization.map (Int.castRingHom ℚ)).natDegree = f.integralNormalization.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  let a : ℚ := f.leadingCoeff
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast leadingCoeff_ne_zero.mpr hf.ne_zero
  let : Invertible a := invertibleOfNonzero ha
  let e := Polynomial.algEquivCMulXAddC a 0
  have he : e (f.integralNormalization.map (Int.castRingHom ℚ)) =
      C (a ^ (f.natDegree - 1)) * f.map (Int.castRingHom ℚ) := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    ext j
    simp only [comp_C_mul_X_coeff, coeff_map, coeff_C_mul, Int.coe_castRingHom, a]
    rw [mul_comm ((f.leadingCoeff : ℚ) ^ _) _]
    exact_mod_cast f.integralNormalization_coeff_mul_leadingCoeff_pow j hd
  have h1 : (e (f.integralNormalization.map (Int.castRingHom ℚ))).natDegree =
      (f.integralNormalization.map (Int.castRingHom ℚ)).natDegree := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ ha, mul_one]
  rw [he, Polynomial.natDegree_C_mul (pow_ne_zero _ ha),
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdegQ] at h1
  exact h1.symm

/-- Integer-coefficient evaluation into `𝓞 K` for a generator `θ : 𝓞 K`. -/
def toInt {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K) : (Fin d → ℤ) →+ 𝓞 K where
  toFun v := ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

@[simp] lemma toInt_apply {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K) (v : Fin d → ℤ) :
    toInt d θ v = ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val := rfl

lemma toInt_T {K : Type*} [Field K] [NumberField K] (g : ℤ[X]) (hg : g.Monic) (θ : 𝓞 K)
    (hθ : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0) (v : Fin g.natDegree → ℤ) :
    toInt g.natDegree θ (OMA.Companion975.T g v) = θ * toInt g.natDegree θ v := by
  have h := OMA.Companion975.eval_T g θ hθ v
  simpa [toInt, OMA.Companion975.vEval, hg.leadingCoeff] using h

lemma toInt_iterate {K : Type*} [Field K] [NumberField K] (g : ℤ[X]) (hg : g.Monic) (θ : 𝓞 K)
    (hθ : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0) (v : Fin g.natDegree → ℤ) (j : ℕ) :
    toInt g.natDegree θ ((OMA.Companion975.T g)^[j] v) = θ ^ j * toInt g.natDegree θ v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', toInt_T g hg θ hθ, ih, pow_succ']
    ring

lemma norm_toInt_eq_det {f : ℤ[X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f))
    (v : Fin f.integralNormalization.natDegree → ℤ) :
    Algebra.norm ℤ (toInt f.integralNormalization.natDegree θ v) =
      (OMA.Companion975.matrix f.integralNormalization v).det := by
  classical
  let g := f.integralNormalization
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hirr : Irreducible F := OMA.Field975.irreducible_normalization f hf hd
  have hdegF : F.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hθroot : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (g.eval₂ (Int.castRingHom (𝓞 K)) θ) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) =
        (AdjoinRoot.of F).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ (AdjoinRoot.of F) (θ : K) (g.map (Int.castRingHom ℚ)) = 0
    rw [hθval]
    exact AdjoinRoot.eval₂_root F
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let b : Module.Basis (Fin g.natDegree) ℚ K := pb.basis.reindex (finCongr hdegF)
  have hb_apply (i : Fin g.natDegree) : b i = (θ : K) ^ i.val := by
    simp [b, pb, AdjoinRoot.powerBasis_gen, hθval]
    rfl
  have hmat : Algebra.leftMulMatrix b ((toInt g.natDegree θ v : 𝓞 K) : K) =
      (OMA.Companion975.matrix g v).map (Int.castRingHom ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Int.coe_castRingHom]
    have hmul : ((toInt g.natDegree θ v : 𝓞 K) : K) * b j =
        ∑ k : Fin g.natDegree, ((OMA.Companion975.matrix g v k j : ℤ) : ℚ) • b k := by
      rw [hb_apply j, mul_comm]
      have hit := congrArg (algebraMap (𝓞 K) K) (toInt_iterate g hg_mon θ hθroot v j.val)
      simp only [map_mul, map_pow] at hit
      rw [← hit]
      simp only [toInt_apply, map_sum, map_mul, map_intCast, map_pow, OMA.Companion975.matrix]
      apply Finset.sum_congr rfl
      intro k _
      rw [hb_apply k, Algebra.smul_def, map_intCast]
    rw [hmul, map_sum]
    simp [b.repr_self, Finsupp.single_apply]
  have hnormQ : ((Algebra.norm ℤ (toInt g.natDegree θ v) : ℤ) : ℚ) =
      ((OMA.Companion975.matrix g v).det : ℚ) := by
    have h1 := Algebra.coe_norm_int (toInt g.natDegree θ v)
    change ((Algebra.norm ℤ (toInt g.natDegree θ v) : ℤ) : ℚ) =
      Algebra.norm ℚ ((toInt g.natDegree θ v : 𝓞 K) : K) at h1
    rw [h1, Algebra.norm_eq_matrix_det b, hmat]
    exact (RingHom.map_det (Int.castRingHom ℚ) (OMA.Companion975.matrix g v)).symm
  exact_mod_cast hnormQ

/-- Way 1: lower bound on the sum of `log (absNorm (span {toInt θ v}))` over `[1, t]^d`. -/
lemma box_norm_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (_hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f)) :
    ∃ C₁ : ℝ, ∀ t : ℕ, 4 * f.integralNormalization.natDegree + 2 ≤ t →
      (t : ℝ) ^ f.integralNormalization.natDegree *
        ((f.integralNormalization.natDegree : ℝ) * Real.log (t : ℝ) - C₁) ≤
      ∑ v ∈ OMA.Occupancy976.box f.integralNormalization.natDegree t,
        Real.log (Ideal.absNorm (Ideal.span {toInt f.integralNormalization.natDegree θ v}) : ℝ) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  let K := OMA.Field975.canonicalField f
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hfinrank : Module.finrank ℚ K = d := by
    have hirr := OMA.Field975.irreducible_normalization f hf hd
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hcard_emb : Fintype.card (K →ₐ[ℚ] ℂ) = d := by
    rw [AlgHom.card ℚ K ℂ, hfinrank]
  refine ⟨(d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1), fun t ht => ?_⟩
  let tailIdx := {i : Fin d // i ≠ ⟨0, hd_pos⟩}
  let tailBox : Finset (tailIdx → ℤ) := Fintype.piFinset (fun _ : tailIdx => Icc 1 (t : ℤ))
  let glue : ℤ × (tailIdx → ℤ) → (Fin d → ℤ) := fun p i =>
    if h : i = ⟨0, hd_pos⟩ then p.1 else p.2 ⟨i, h⟩
  have hbij : ∑ v ∈ OMA.Occupancy976.box d t,
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
      ∑ u ∈ tailBox, ∑ v₀ ∈ Icc 1 (t : ℤ),
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_bij (fun p _ => glue (p.2, p.1))
    · intro p hp
      obtain ⟨hu, hv₀⟩ := mem_product.mp hp
      rw [OMA.Occupancy976.mem_box]
      intro i
      dsimp only [glue]
      split_ifs with hi
      · exact mem_Icc.mp hv₀
      · exact mem_Icc.mp (Fintype.mem_piFinset.mp hu ⟨i, hi⟩)
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · funext j
        have h := congrFun heq j.1
        simp only [glue, dif_neg j.2] at h
        exact h
      · have h := congrFun heq ⟨0, hd_pos⟩
        simp only [glue, dif_pos rfl] at h
        exact h
    · intro v hv
      refine ⟨(fun j => v j.1, v ⟨0, hd_pos⟩), ?_, ?_⟩
      · refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr
          (OMA.Occupancy976.mem_box.mp hv j.1)), mem_Icc.mpr (OMA.Occupancy976.mem_box.mp hv _)⟩
      · funext i
        dsimp only [glue]
        split_ifs with hi
        · rw [hi]
        · rfl
    · intro _ _; rfl
  rw [hbij]
  have htail_card : (tailBox.card : ℝ) = (t : ℝ) ^ (d - 1) := by
    have hcard_idx : Fintype.card tailIdx = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [tailBox, Fintype.card_piFinset, Int.card_Icc, hcard_idx]
  have hper_u : ∀ u ∈ tailBox,
      (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1)) ≤
      ∑ v₀ ∈ Icc 1 (t : ℤ),
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
    intro u hu
    let β : K := ∑ i ∈ univ.erase ⟨0, hd_pos⟩,
      ((glue (0, u) i : ℤ) : K) * (θ : K) ^ i.val
    let bad : Finset ℤ := (univ : Finset (K →ₐ[ℚ] ℂ)).biUnion
      (fun σ => (Icc 1 (t : ℤ)).filter (fun v₀ : ℤ => |(v₀ : ℝ) - (-(σ β).re)| < 1))
    let good : Finset ℤ := Icc 1 (t : ℤ) \ bad
    have hbad_card : bad.card ≤ 2 * d := by
      calc bad.card ≤ ∑ σ ∈ (univ : Finset (K →ₐ[ℚ] ℂ)),
            ((Icc 1 (t : ℤ)).filter (fun v₀ : ℤ => |(v₀ : ℝ) - (-(σ β).re)| < 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ (univ : Finset (K →ₐ[ℚ] ℂ)), 2 :=
            Finset.sum_le_sum fun σ _ => card_filter_abs_lt_one_le_two t (-(σ β).re)
        _ = 2 * d := by simp [hcard_emb, mul_comm]
    have hgood_le : good.card ≤ t := by
      have : good.card ≤ (Icc 1 (t : ℤ)).card := card_le_card sdiff_subset
      simpa [Int.card_Icc] using this
    have hgood_ge : t ≤ good.card + 2 * d := by
      have h1 : (Icc 1 (t : ℤ)).card ≤ good.card + bad.card := by
        have hsd : good.card + (Icc 1 (t : ℤ) ∩ bad).card = (Icc 1 (t : ℤ)).card :=
          card_sdiff_add_card_inter (Icc 1 (t : ℤ)) bad
        have hinter : (Icc 1 (t : ℤ) ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
        omega
      simp only [Int.card_Icc] at h1
      omega
    have hgood_mem : ∀ v₀ ∈ good, ∀ σ : K →ₐ[ℚ] ℂ, 1 ≤ |(v₀ : ℝ) - (-(σ β).re)| := by
      intro v₀ hv₀ σ
      obtain ⟨hv_icc, hv_nbad⟩ := mem_sdiff.mp hv₀
      by_contra! hlt
      exact hv_nbad (mem_biUnion.mpr ⟨σ, mem_univ σ, mem_filter.mpr ⟨hv_icc, hlt⟩⟩)
    have hterm_ge : ∀ v₀ ∈ good,
        ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)| ≤
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
      intro v₀ hv₀
      have hglue_box : glue (v₀, u) ∈ OMA.Occupancy976.box d t := by
        rw [OMA.Occupancy976.mem_box]
        intro i; dsimp only [glue]
        split_ifs with hi
        · exact mem_Icc.mp (mem_sdiff.mp hv₀).1
        · exact mem_Icc.mp (Fintype.mem_piFinset.mp hu ⟨i, hi⟩)
      have hvalK : ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) = (v₀ : K) + β := by
        change (algebraMap (𝓞 K) K) (toInt d θ (glue (v₀, u))) = (v₀ : K) + β
        simp only [toInt_apply, map_sum, map_mul, map_intCast, map_pow]
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, hd_pos⟩ : Fin d))]
        simp only [glue, dif_pos rfl, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ ⟨0, hd_pos⟩ := (mem_erase.mp hi).1
        simp only [glue, dif_neg hne]
        rfl
      have hprodC : (((Algebra.norm ℤ (toInt d θ (glue (v₀, u))) : ℤ) : ℂ)) =
          ∏ σ : K →ₐ[ℚ] ℂ, ((v₀ : ℂ) + σ β) := by
        have h1 : algebraMap ℚ ℂ (Algebra.norm ℚ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K)) =
            ∏ σ : K →ₐ[ℚ] ℂ, σ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) :=
          Algebra.norm_eq_prod_embeddings ℚ ℂ _
        have h2 : Algebra.norm ℚ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) =
            (Algebra.norm ℤ (toInt d θ (glue (v₀, u))) : ℚ) :=
          (Algebra.coe_norm_int _).symm
        rw [h2] at h1
        simp only [map_intCast] at h1
        rw [h1]
        apply Finset.prod_congr rfl
        intro σ _
        rw [hvalK, map_add, map_intCast]
      have hnormR : (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) =
          ∏ σ : K →ₐ[ℚ] ℂ, ‖(v₀ : ℂ) + σ β‖ := by
        rw [Ideal.absNorm_span_singleton]
        have hnorm_eq := congrArg (fun z : ℂ => ‖z‖) hprodC
        rw [Complex.norm_intCast, norm_prod] at hnorm_eq
        simpa only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using hnorm_eq
      rw [hnormR, Real.log_prod (fun σ _ => by
        have hre : 1 ≤ |(v₀ : ℝ) + (σ β).re| := by
          simpa [sub_neg_eq_add] using hgood_mem v₀ hv₀ σ
        have hle' : |(v₀ : ℝ) + (σ β).re| ≤ ‖(v₀ : ℂ) + σ β‖ := by
          have := Complex.abs_re_le_norm ((v₀ : ℂ) + σ β)
          simpa using this
        linarith)]
      apply Finset.sum_le_sum
      intro σ _
      have hre : 1 ≤ |(v₀ : ℝ) + (σ β).re| := by
        simpa [sub_neg_eq_add] using hgood_mem v₀ hv₀ σ
      have hle' : |(v₀ : ℝ) + (σ β).re| ≤ ‖(v₀ : ℂ) + σ β‖ := by
        have := Complex.abs_re_le_norm ((v₀ : ℂ) + σ β)
        simpa using this
      rw [sub_neg_eq_add]
      exact Real.log_le_log (by linarith) hle'
    have hsum_ge : ∑ v₀ ∈ good, ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)| ≤
        ∑ v₀ ∈ Icc 1 (t : ℤ),
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
      calc ∑ v₀ ∈ good, ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)|
          ≤ ∑ v₀ ∈ good, Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ v₀ ∈ Icc 1 (t : ℤ),
              Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
              (fun _ _ _ => Real.log_natCast_nonneg _)
    rw [Finset.sum_comm] at hsum_ge
    have hper_emb : (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1)) ≤
        ∑ σ : K →ₐ[ℚ] ℂ, ∑ v₀ ∈ good, Real.log |(v₀ : ℝ) - (-(σ β).re)| := by
      calc (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))
          = ∑ _σ : K →ₐ[ℚ] ℂ, ((t : ℝ) * Real.log (t : ℝ) - (2 * (d : ℝ) + Real.log 4 + 1) * (t : ℝ)) := by
            simp [hcard_emb]; ring
        _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ∑ v₀ ∈ good, Real.log |(v₀ : ℝ) - (-(σ β).re)| :=
            Finset.sum_le_sum fun σ _ => sum_log_dist_ge t d hd_pos ht (-(σ β).re) good hgood_le hgood_ge
              (fun v₀ hv₀ => hgood_mem v₀ hv₀ σ)
    exact hper_emb.trans hsum_ge
  calc (t : ℝ) ^ d * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))
      = (t : ℝ) ^ (d - 1) * ((t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
    _ = ∑ _u ∈ tailBox, ((t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, htail_card]
    _ ≤ _ := Finset.sum_le_sum hper_u

/-- Universal shaved upper bound on ideal occupancy in `[1, t]^d`. -/
lemma ideal_box_upper (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f)) :
    ∃ C_rep : ℕ, 0 < C_rep ∧
      ∀ (I : Ideal (𝓞 (OMA.Field975.canonicalField f))), I ≠ ⊥ →
        let g := f.integralNormalization
        let d := g.natDegree
        let φ : (Fin d → ℤ) →+ (𝓞 (OMA.Field975.canonicalField f) ⧸ I) :=
          (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
        let Q := Nat.card φ.range
        0 < Q ∧ Q ≤ I.absNorm ∧
        (∀ t : ℕ, Q * ((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ I)).card ≤
          (t + 2 * C_rep * OMA.Box975.radius d Q) ^ d) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hθroot : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (g.eval₂ (Int.castRingHom (𝓞 K)) θ) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) =
        (AdjoinRoot.of F).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ (AdjoinRoot.of F) (θ : K) (g.map (Int.castRingHom ℚ)) = 0
    rw [hθval]
    exact AdjoinRoot.eval₂_root F
  let Kstep := OMA.Companion975.stepSize g ^ d
  have hstep : 0 < OMA.Companion975.stepSize g := by unfold OMA.Companion975.stepSize; omega
  have hKstep : 0 < Kstep := pow_pos hstep _
  refine ⟨d * Kstep, Nat.mul_pos hd_pos hKstep, fun I hI => ?_⟩
  let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
  let Q := Nat.card φ.range
  have hI_pos : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hfin_quot : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp hI_pos.ne'
  have hfin_range : Finite φ.range := Subtype.finite
  have hQ_pos : 0 < Q := Nat.card_pos
  have hQ_le : Q ≤ I.absNorm := by
    have h1 : Nat.card φ.range ≤ Nat.card (𝓞 K ⧸ I) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot]
      rfl
    exact h1.trans_eq h2
  refine ⟨hQ_pos, hQ_le, fun t => ?_⟩
  let r := OMA.Box975.radius d Q
  -- Step 1: pigeonhole to get nonzero short vector b ∈ ker φ
  have hshort : ∃ b : Fin d → ℤ, b ≠ 0 ∧ (∀ i, (b i).natAbs ≤ r) ∧ φ b = 0 := by
    let : Fintype φ.range := Fintype.ofFinite _
    let E : (Fin d → Fin (r + 1)) → φ.range := fun u => ⟨φ (fun i => (u i).val), ⟨_, rfl⟩⟩
    have hlt : Fintype.card φ.range < Fintype.card (Fin d → Fin (r + 1)) := by
      rw [← Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_fin]
      exact OMA.Box975.lt_succ_radius_pow (q := Q) hd_pos
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt E hlt
    let b : Fin d → ℤ := fun i => ((u i).val : ℤ) - ((v i).val : ℤ)
    refine ⟨b, ?_, ?_, ?_⟩
    · intro hb
      apply huv
      funext i; apply Fin.ext
      have := congrFun hb i
      dsimp [b] at this; omega
    · intro i
      have hu := (u i).isLt
      have hv := (v i).isLt
      dsimp [b]; omega
    · have heq' : φ (fun i => (u i).val) = φ (fun i => (v i).val) := congrArg Subtype.val heq
      have hsub : b = (fun i => ((u i).val : ℤ)) - (fun i => ((v i).val : ℤ)) := rfl
      rw [hsub, map_sub, heq', sub_self]
  obtain ⟨b, hb0, hb_bnd, hb_ker⟩ := hshort
  have hb_memI : toInt d θ b ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hb_ker
  -- Step 2: companion matrix A = matrix g b has columns in ker φ and det ≠ 0
  let A := OMA.Companion975.matrix g b
  have hA_det : A.det ≠ 0 := OMA.Companion975.det_ne_zero g hg_irr hd_pos.ne' b hb0
  have hA_bnd (i j : Fin d) : (A i j).natAbs ≤ Kstep * r :=
    (OMA.Companion975.iterate_bound g r b hb_bnd j.val i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hstep j.isLt.le))
  have hA_col (j : Fin d) : φ (A.col j) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    change toInt d θ ((OMA.Companion975.T g)^[j.val] b) ∈ I
    rw [toInt_iterate g hg_mon θ hθroot b j.val]
    exact I.mul_mem_left _ hb_memI
  -- Step 3: short representatives for every u ∈ φ.range
  let R := d * Kstep * r
  have hrep : ∀ u : φ.range, ∃ w : Fin d → ℤ, (∀ i, (w i).natAbs ≤ R) ∧ φ w = u.1 := by
    intro u
    obtain ⟨v₀, hv₀⟩ := u.2
    obtain ⟨c, hc⟩ := OMA.ShortRep976.round A hA_det hA_bnd v₀
    let w : Fin d → ℤ := fun i => v₀ i - ∑ j, A i j * c j
    refine ⟨w, fun i => (hc i).trans_eq (Nat.mul_assoc _ _ _).symm, ?_⟩
    have hsum_eq : (fun i => ∑ j, A i j * c j) = ∑ j : Fin d, c j • A.col j := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsub : w = v₀ - ∑ j : Fin d, c j • A.col j := by
      rw [← hsum_eq]; rfl
    rw [hsub, map_sub, map_sum, hv₀]
    have hz : ∑ j : Fin d, φ (c j • A.col j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [map_zsmul, hA_col j, smul_zero]
    rw [hz, sub_zero]
  choose w hw_bnd hw_eq using hrep
  -- Step 4: dual shaved injection φ.range × (box d t ∩ I) ↪ box d (t + 2 * R)
  let : Fintype φ.range := Fintype.ofFinite _
  let target := (OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ I)
  let shift (u : φ.range) (v : Fin d → ℤ) (i : Fin d) : ℤ := v i + w u i + (R : ℤ)
  have hinj : ((Finset.univ : Finset φ.range) ×ˢ target).card ≤ (OMA.Occupancy976.box d (t + 2 * R)).card := by
    apply Finset.card_le_card_of_injOn (fun p => shift p.1 p.2)
    · intro p hp
      obtain ⟨-, hv⟩ := mem_product.mp hp
      have hvbox := OMA.Occupancy976.mem_box.mp (mem_filter.mp hv).1
      dsimp only
      rw [Finset.mem_coe, OMA.Occupancy976.mem_box]
      intro i
      have h1 := hvbox i
      have h2 := hw_bnd p.1 i
      dsimp only [shift]
      push_cast
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hv₁ : φ p₁.2 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_filter.mp (mem_product.mp hp₁).2).2
      have hv₂ : φ p₂.2 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_filter.mp (mem_product.mp hp₂).2).2
      have hφeq := congrArg φ heq
      have hshift_add (p : φ.range × (Fin d → ℤ)) :
          shift p.1 p.2 = p.2 + w p.1 + (fun _ => (R : ℤ)) := rfl
      rw [hshift_add p₁, hshift_add p₂, map_add, map_add, map_add, map_add, hv₁, hv₂,
        zero_add, zero_add, hw_eq p₁.1, hw_eq p₂.1] at hφeq
      have hu : p₁.1 = p₂.1 := Subtype.ext (add_right_cancel hφeq)
      apply Prod.ext hu
      funext i
      have hi := congrFun heq i
      dsimp only [shift] at hi
      rw [hu] at hi
      omega
  have h2R : 2 * R = 2 * (d * Kstep) * r := by dsimp [R]; ring
  have hfin : Q * target.card ≤ (t + 2 * (d * Kstep) * r) ^ d := by
    simpa [card_product, Nat.card_eq_fintype_card, Q, target, OMA.Occupancy976.card_box, h2R] using hinj
  exact hfin

/-- Index comparison between `I.absNorm` and `Q = Nat.card φ.range`. -/
lemma ideal_index_bounds {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K)
    (hgen : (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup)
    (hfin : Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule))
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
    let E₀ := Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule)
    I.absNorm ≤ E₀ * Nat.card φ.range ∧
    (Nat.Coprime (RingOfIntegers.exponent θ) I.absNorm → Nat.card φ.range = I.absNorm) := by
  classical
  let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
  let A := (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup
  have hI_pos : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hfin_quot : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp hI_pos.ne'
  have hcard_quot : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot]; rfl
  constructor
  · -- Surjection (𝓞 K ⧸ A) ↠ (𝓞 K ⧸ I) ⧸ φ.range
    let ψ : 𝓞 K →+ (𝓞 K ⧸ I) ⧸ φ.range :=
      (QuotientAddGroup.mk' φ.range).comp (Ideal.Quotient.mk I).toAddMonoidHom
    have hA_ker : A ≤ ψ.ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change (Ideal.Quotient.mk I x : (𝓞 K ⧸ I) ⧸ φ.range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      dsimp only [A] at hx
      rw [← hgen] at hx
      obtain ⟨v, rfl⟩ := hx
      exact ⟨v, rfl⟩
    let qmap := QuotientAddGroup.lift A ψ hA_ker
    have hsurj : Function.Surjective qmap := by
      intro z
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective φ.range z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨QuotientAddGroup.mk' A x, rfl⟩
    have : Finite (𝓞 K ⧸ A) := hfin
    have hcard_le : Nat.card ((𝓞 K ⧸ I) ⧸ φ.range) ≤ Nat.card (𝓞 K ⧸ A) :=
      Nat.card_le_card_of_surjective qmap hsurj
    have hmul : Nat.card ((𝓞 K ⧸ I) ⧸ φ.range) * Nat.card φ.range = Nat.card (𝓞 K ⧸ I) := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range]
    rw [← hcard_quot, ← hmul]
    exact Nat.mul_le_mul_right _ hcard_le
  · intro hcop
    rw [← hcard_quot]
    have htop : φ.range = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hE_cond : (RingOfIntegers.exponent θ : 𝓞 K) ∈ conductor ℤ θ := by
        rw [RingOfIntegers.exponent_eq_sInf]
        have hE0_pos : 0 < Nat.card (𝓞 K ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) := Nat.card_pos
        have hE0_cond : (Nat.card (𝓞 K ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) : 𝓞 K) ∈ conductor ℤ θ := by
          apply mem_conductor_iff.mpr
          intro b
          change (Nat.card _ : 𝓞 K) * b ∈ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule
          rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero]
          change (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.mkQ (_ • b) = 0
          rw [map_nsmul]
          exact card_nsmul_eq_zero'
        exact (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ (n : 𝓞 K) ∈ conductor ℤ θ}) ⟨_, hE0_pos, hE0_cond⟩).2
      have hEx_mem : (RingOfIntegers.exponent θ : 𝓞 K) * x ∈ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup := by
        exact mem_conductor_iff.mp hE_cond x
      rw [← hgen] at hEx_mem
      obtain ⟨v, hv⟩ := hEx_mem
      -- Bézout: a * E + b * I.absNorm = 1
      have hbez := Nat.gcd_eq_gcd_ab (RingOfIntegers.exponent θ) I.absNorm
      rw [hcop.gcd_eq_one] at hbez
      let a : ℤ := Nat.gcdA (RingOfIntegers.exponent θ) I.absNorm
      let b : ℤ := Nat.gcdB (RingOfIntegers.exponent θ) I.absNorm
      refine ⟨a • v, ?_⟩
      change Ideal.Quotient.mk I (toInt d θ (a • v)) = Ideal.Quotient.mk I x
      rw [map_zsmul, hv, zsmul_eq_mul, ← sub_eq_zero]
      -- Show (a * E * x - x) ∈ I
      have hdiff : (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - x =
          -((b : 𝓞 K) * (I.absNorm : 𝓞 K) * x) := by
        have hbez' : (1 : 𝓞 K) = (RingOfIntegers.exponent θ : 𝓞 K) * (a : 𝓞 K) +
            (I.absNorm : 𝓞 K) * (b : 𝓞 K) := by
          have := congrArg (Int.castRingHom (𝓞 K)) hbez
          simpa using this
        calc (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - x
            = (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - (1 : 𝓞 K) * x := by rw [one_mul]
          _ = (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) -
                ((RingOfIntegers.exponent θ : 𝓞 K) * (a : 𝓞 K) + (I.absNorm : 𝓞 K) * (b : 𝓞 K)) * x := by
                rw [← hbez']
          _ = -((b : 𝓞 K) * (I.absNorm : 𝓞 K) * x) := by ring
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, hdiff]
      exact I.neg_mem (I.mul_mem_right x (I.mul_mem_left (b : 𝓞 K) (Ideal.absNorm_mem I)))
    rw [htop]
    exact Nat.card_congr (AddSubgroup.topEquiv.toEquiv)

/-- Prime ideal classification: every nonzero prime ideal `P` of `𝓞 K` lies over a unique
rational prime `p`, divides `span {p}`, and has `P.absNorm = p^m` for `1 ≤ m ≤ d`. -/
lemma prime_ideal_absNorm_prime_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : Prime P) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧
      P.absNorm ∣ p ^ Module.finrank ℤ (𝓞 K) ∧ p ∣ P.absNorm := by
  have hPne : P ≠ ⊥ := hP.ne_zero
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hN0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hPne
  have hN1 : P.absNorm ≠ 1 := by
    intro h1
    exact hPprime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
  -- Find a prime factor p of P.absNorm such that (p : 𝓞 K) ∈ P
  have hex : ∀ m : ℕ, 0 < m → (m : 𝓞 K) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 K) ∈ P := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmp
      by_cases hm1 : m = 1
      · subst hm1
        rw [Nat.cast_one] at hmp
        exfalso
        exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hmp isUnit_one)
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpm : p ∣ m := Nat.minFac_dvd m
        obtain ⟨q, hq⟩ := hpm
        have hqpos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hm)
        have hqlt : q < m := by nlinarith [hp.two_le]
        rw [hq, Nat.cast_mul] at hmp
        rcases hPprime.mem_or_mem hmp with hpP | hqP
        · exact ⟨p, hp, hq ▸ dvd_mul_right p q, hpP⟩
        · obtain ⟨r, hr, hrq, hrP⟩ := ih q hqlt hqpos hqP
          exact ⟨r, hr, hrq.trans (hq ▸ dvd_mul_left q p), hrP⟩
  obtain ⟨p, hp, hpN, hpP⟩ := hex P.absNorm (Nat.pos_of_ne_zero hN0) hmem
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpP
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hdvd
  exact ⟨p, hp, hpP, hdvd, hpN⟩

/-- At most `d` prime ideals of `𝓞 K` contain a rational prime `p`. -/
lemma card_primes_over_le {K : Type*} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset).card ≤
      Module.finrank ℤ (𝓞 K) := by
  classical
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
  have hsp : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).prod =
      Ideal.span {(p : 𝓞 K)} :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hsp)
  have hnorm_prod : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).map
      Ideal.absNorm).prod = p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← map_multiset_prod, hprod, Ideal.absNorm_span_natCast]
  have hle_each : ∀ P ∈ s, p ≤ P.absNorm := by
    intro P hP
    have hPmem := Multiset.mem_toFinset.mp hP
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
    have hPle : Ideal.span {(p : 𝓞 K)} ≤ P := Ideal.dvd_iff_le.mp hPdvd
    obtain ⟨q, hq, hqP, -, hqN⟩ := prime_ideal_absNorm_prime_pow P hPprime
    have hqp : q = p := by
      have hpP : (p : 𝓞 K) ∈ P := hPle (Ideal.subset_span rfl)
      by_contra hne
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
      have hbez := Nat.gcd_eq_gcd_ab p q
      rw [hcop.gcd_eq_one] at hbez
      have h1 : (1 : 𝓞 K) ∈ P := by
        have hbez' : (1 : 𝓞 K) = (p : 𝓞 K) * (Nat.gcdA p q : 𝓞 K) +
            (q : 𝓞 K) * (Nat.gcdB p q : 𝓞 K) := by
          have := congrArg (Int.castRingHom (𝓞 K)) hbez
          simpa using this
        rw [hbez']
        exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hqP)
      exact (Ideal.isPrime_of_prime hPprime).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    rw [hqp] at hqN
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hqN
  have hpow_le : p ^ s.card ≤ p ^ Module.finrank ℤ (𝓞 K) := by
    calc p ^ s.card = ∏ _P ∈ s, p := by simp
      _ ≤ ∏ P ∈ s, P.absNorm := Finset.prod_le_prod' hle_each
      _ ≤ ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).map
            Ideal.absNorm).prod := by
          change (s.val.map Ideal.absNorm).prod ≤ _
          have hsub : s.val ≤ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}) :=
            Multiset.dedup_le _
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
          rw [ht, Multiset.map_add, Multiset.prod_add]
          apply Nat.le_mul_of_pos_right
          apply Multiset.prod_pos
          intro x hx
          obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
          have hQmem : Q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}) :=
            ht ▸ Multiset.mem_add.mpr (Or.inr hQ)
          exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQmem).ne_zero)
      _ = p ^ Module.finrank ℤ (𝓞 K) := hnorm_prod
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-- Helper: `(1 + u)^d ≤ 1 + (2^d * max 1 M^(d-1)) * u` for `0 ≤ u ≤ M`. -/
lemma one_add_pow_le_linear (d : ℕ) (M u : ℝ) (hM : 1 ≤ M) (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (1 + u) ^ d ≤ 1 + (d : ℝ) * (2 * M) ^ d * u := by
  have h1 : 1 + u ≤ 2 * M := by linarith
  induction d with
  | zero => simp
  | succ k ih =>
    have hM2 : 1 ≤ 2 * M := by linarith
    have hpow_le : (2 * M) ^ k ≤ (2 * M) ^ (k + 1) :=
      pow_le_pow_right₀ hM2 (Nat.le_succ k)
    have hstep : (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
    rw [hstep]
    have hbound1 : (1 + u) ^ k ≤ (2 * M) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    have hbound2 : (1 + u) ^ k * (1 + u) = (1 + u) ^ k + (1 + u) ^ k * u := by ring
    rw [hbound2]
    have h2 : (1 + u) ^ k * u ≤ (2 * M) ^ (k + 1) * u :=
      mul_le_mul_of_nonneg_right (hbound1.trans hpow_le) hu0
    have h3 : (k : ℝ) * (2 * M) ^ k * u ≤ (k : ℝ) * (2 * M) ^ (k + 1) * u := by
      have : (0 : ℝ) ≤ (k : ℝ) * u := by positivity
      nlinarith
    push_cast
    linarith

lemma multiset_map_sum_eq_sum_count {α : Type*} [DecidableEq α] (s : Multiset α) (f : α → ℝ) :
    (s.map f).sum = ∑ a ∈ s.toFinset, (Multiset.count a s : ℝ) * f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit := Finset.add_sum_erase s.toFinset (fun x => (Multiset.count x (a ::ₘ s) : ℝ) * f x) ha
      have hsplit' := Finset.add_sum_erase s.toFinset (fun x => (Multiset.count x s : ℝ) * f x) ha
      rw [← hsplit, ← hsplit']
      have hrest : ∑ x ∈ s.toFinset.erase a, (Multiset.count x (a ::ₘ s) : ℝ) * f x =
          ∑ x ∈ s.toFinset.erase a, (Multiset.count x s : ℝ) * f x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      push_cast; ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self]
      have ha0 : Multiset.count a s = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
      have hrest : ∑ x ∈ s.toFinset, (Multiset.count x (a ::ₘ s) : ℝ) * f x =
          ∑ x ∈ s.toFinset, (Multiset.count x s : ℝ) * f x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [ha0, hrest]; simp

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma toInt_range_eq_adjoin {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K)
    (hdeg : (minpoly ℤ θ).natDegree = d) :
    (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup := by
  let A : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val ∈ A
    apply A.sum_mem
    intro i _
    exact A.mul_mem (A.intCast_mem (v i)) (A.pow_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) i.val)
  · intro hxA
    let pbA := Algebra.adjoin.powerBasis' θ.isIntegral
    have hdim : pbA.dim = d := by rw [Algebra.adjoin.powerBasis'_dim, hdeg]
    let c := pbA.basis.repr ⟨x, hxA⟩
    refine ⟨fun i => c (finCongr hdim.symm i), ?_⟩
    have hrepr := pbA.basis.sum_repr ⟨x, hxA⟩
    have hval := congrArg Subtype.val hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, zsmul_eq_mul, pbA.basis_eq_pow] at hval
    rw [← hval, toInt_apply]
    refine Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i => ?_
    have hgen_val : (pbA.gen : 𝓞 K) = θ :=
      congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen θ.isIntegral)
    change (c (finCongr hdim.symm i) : 𝓞 K) * θ ^ i.val =
      ((c (finCongr hdim.symm i) : A) * pbA.gen ^ ((finCongr hdim.symm i).val) : 𝓞 K)
    rw [show ((c (finCongr hdim.symm i) : A) : 𝓞 K) = (c (finCongr hdim.symm i) : 𝓞 K) from
      map_intCast A.val _, hgen_val]
    rfl

lemma finite_quotient_adjoin {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hdeg : (minpoly ℤ θ).natDegree = Module.finrank ℤ (𝓞 K)) :
    Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) := by
  apply Submodule.finiteQuotientOfFreeOfRankEq
  change Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) = _
  rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim, hdeg]

set_option maxHeartbeats 1600000 in
/-- Sharp root-weighted Mertens lower bound: `log N - C ≤ ∑_{p ≤ N} ρ_f(p) log p / p`. -/
theorem mertens_rho_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) - C ≤
        ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  let : Fact (Irreducible (OMA.Field975.definingPolynomial f)) :=
    ⟨OMA.Field975.irreducible_normalization f hf hd⟩
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hx : Polynomial.aeval (AdjoinRoot.root F) g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ]
    change Polynomial.aeval (AdjoinRoot.root F) F = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root F
  let θ : 𝓞 K := ⟨AdjoinRoot.root F, ⟨g, hg_mon, hx⟩⟩
  have hθval : (θ : K) = AdjoinRoot.root F := rfl
  have hmin : minpoly ℤ θ = g := by
    rw [← RingOfIntegers.minpoly_coe]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ (AdjoinRoot.root F)).map (algebraMap ℤ ℚ) = F
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ⟨g, hg_mon, hx⟩]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (hg_mon.map _)
      (OMA.Field975.irreducible_normalization f hf hd).ne_zero
  have hfinrankZ : Module.finrank ℤ (𝓞 K) = d := by
    rw [RingOfIntegers.rank, (AdjoinRoot.powerBasis
      (OMA.Field975.irreducible_normalization f hf hd).ne_zero).finrank]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hgen : (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup :=
    toInt_range_eq_adjoin d θ (by rw [hmin])
  have hfin_adjoin : Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) :=
    finite_quotient_adjoin θ (by rw [hmin, hfinrankZ])
  let E₀ := Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule)
  have hE₀_pos : 0 < E₀ := Nat.card_pos
  have hE_pos : 0 < RingOfIntegers.exponent θ :=
    OMA.Field975.exponent_pos θ (by rw [hmin, ← RingOfIntegers.rank, hfinrankZ])
  -- Get canonical link M
  obtain ⟨Mlink, hMlink_pos, hlink⟩ := OMA.Field975.canonical_link f hf hd
  let Mbad := Mlink * RingOfIntegers.exponent θ
  have hMbad_pos : 0 < Mbad := Nat.mul_pos hMlink_pos hE_pos
  -- Get box_norm_lower, ideal_box_upper, determinant_bound, Weighted976.radius
  obtain ⟨C₁, hlow⟩ := box_norm_lower f hf hd θ hθval
  obtain ⟨C_rep, hCrep_pos, hbox_up⟩ := ideal_box_upper f hf hd θ hθval
  obtain ⟨Kdet, hKdet⟩ := OMA.Companion975.determinant_bound g
  let K₀ := Kdet + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  obtain ⟨A_wt, hA_wt_nn, hwt⟩ := OMA.Weighted976.radius d hd_pos (fun _ => (d : ℝ)) d
    (by positivity) (fun _ _ => le_rfl)
  -- Constants for error terms
  let Mslope : ℝ := max 1 (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ)))
  have hMslope1 : 1 ≤ Mslope := le_max_left _ _
  let C_lin : ℝ := (d : ℝ) * (2 * Mslope) ^ d * (2 * (C_rep : ℝ))
  let C_box : ℝ := (1 + Mslope) ^ d
  have hCbox_nn : 0 ≤ C_box := by positivity
  -- Summability of log p / p^(3/2) or log p / p^2
  have hsum_p2 : Summable (fun p : ℕ => Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
    have h32 : Summable (fun p : ℕ => 2 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 / 2 : ℝ))).mul_left 2 |>.congr
        (fun p => by ring)
    apply Summable.of_nonneg_of_le (fun p => div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      (fun p => ?_) h32
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hpR : (0 : ℝ) < p := by exact_mod_cast hp
      have hlog := Real.log_natCast_le_rpow_div p (by norm_num : (0 : ℝ) < 1 / 2)
      have hhalf : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 2 := by
        rw [← Real.rpow_add hpR]; norm_num
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hpR _)]
      have : Real.log (p : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (p : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hpR.le _)
      linarith [show ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (p : ℝ) ^ (3 / 2 : ℝ) = 2 * (p : ℝ) ^ 2 by
        rw [div_mul_eq_mul_div, hhalf]; ring]
  let S_p2 : ℝ := ∑' p : ℕ, Real.log (p : ℝ) / ((p : ℝ) ^ 2)
  have hS_p2_nn : 0 ≤ S_p2 := tsum_nonneg fun p => div_nonneg (Real.log_natCast_nonneg p) (by positivity)
  let C_bad : ℝ := C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) *
    ∑ p ∈ Mbad.primeFactors, Real.log (p : ℝ) * 2
  let C_hi : ℝ := C_box * (d : ℝ) * (d : ℝ) * 2 * S_p2
  let C_err : ℝ := C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) + C_bad + C_hi
  let C_tot : ℝ := C₁ + Real.log (K₀ : ℝ) + (d : ℝ) * Real.log 2 + C_err
  -- Core box estimate at scale N_t = K₀ * t^d
  have hcore (t : ℕ) (ht : 4 * d + 2 ≤ t) :
      Real.log ((K₀ * t ^ d : ℕ) : ℝ) - (C₁ + Real.log (K₀ : ℝ) + C_err) ≤
        ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
    let N := K₀ * t ^ d
    have ht_pos : 0 < t := by omega
    have htR : (0 : ℝ) < t := by exact_mod_cast ht_pos
    have htd_pos : (0 : ℝ) < (t : ℝ) ^ d := by positivity
    have hN_pos : 0 < N := Nat.mul_pos hK₀_pos (pow_pos ht_pos d)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    -- Bound on absNorm (span {toInt v}) for v ∈ box d t
    have hnorm_le : ∀ v ∈ OMA.Occupancy976.box d t,
        0 < Ideal.absNorm (Ideal.span {toInt d θ v}) ∧
        Ideal.absNorm (Ideal.span {toInt d θ v}) ≤ N := by
      intro v hv
      have hv0 : v ≠ 0 := OMA.Occupancy976.nonzero hd_pos hv
      have hdet0 : (OMA.Companion975.matrix g v).det ≠ 0 :=
        OMA.Companion975.det_ne_zero g hg_irr hd_pos.ne' v hv0
      have heq : Ideal.absNorm (Ideal.span {toInt d θ v}) =
          (OMA.Companion975.matrix g v).det.natAbs := by
        rw [Ideal.absNorm_span_singleton, norm_toInt_eq_det hf hd θ hθval v]
      rw [heq]
      refine ⟨Int.natAbs_pos.mpr hdet0, ?_⟩
      have hbnd := hKdet t v (fun i => by
        have := OMA.Occupancy976.mem_box.mp hv i; omega)
      exact hbnd.trans (Nat.mul_le_mul_right _ (Nat.le_succ Kdet))
    -- Finite set of all prime ideals of norm ≤ N
    let allP : Finset (Ideal (𝓞 K)) :=
      (N.primesLE).biUnion fun p =>
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
    have hallP_prime : ∀ P ∈ allP, Prime P := by
      intro P hP
      obtain ⟨p, hp, hPm⟩ := mem_biUnion.mp hP
      exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPm)
    -- For every v ∈ box d t, expand log (absNorm (span {toInt v})) as sum over P ∈ allP, k ∈ Icc 1 (Nat.log 2 N)
    let L := Nat.log 2 N
    have hexpand : ∀ v ∈ OMA.Occupancy976.box d t,
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
          ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
            if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 := by
      intro v hv
      obtain ⟨hpos_v, hle_v⟩ := hnorm_le v hv
      let J := Ideal.span {toInt d θ v}
      have hJ0 : J ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr hpos_v.ne'
      have hJprod : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ0)
      have hJnorm : J.absNorm = ((UniqueFactorizationMonoid.normalizedFactors J).map Ideal.absNorm).prod := by
        rw [← map_multiset_prod, hJprod]
      rw [hJnorm, Nat.cast_multiset_prod, Real.log_multiset_prod (by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hn
        exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
          (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero))]
      rw [Multiset.map_map, Function.comp_def, Multiset.map_map, Function.comp_def,
        multiset_map_sum_eq_sum_count]
      -- Each factor P of J lies in allP and has multiplicity ≤ L
      have hsub_allP : (UniqueFactorizationMonoid.normalizedFactors J).toFinset ⊆ allP := by
        intro P hP
        have hPmem := Multiset.mem_toFinset.mp hP
        have hPprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
        have hPdvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
        have hPnorm_le : P.absNorm ≤ N :=
          (Nat.le_of_dvd hpos_v (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd))).trans hle_v
        obtain ⟨p, hp, hpP, -, hpN⟩ := prime_ideal_absNorm_prime_pow P hPprime
        have hp_le : p ≤ N :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hpN).trans hPnorm_le
        refine mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, Multiset.mem_toFinset.mpr ?_⟩
        have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
        have hPdvd_p : P ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
        obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0 hPprime.irreducible hPdvd_p
        rwa [associated_iff_eq.mp hQass]
      rw [Finset.sum_subset hsub_allP (fun P _ hPnot => by
        have : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hPnot (Multiset.mem_toFinset.mpr h))
        simp [this])]
      apply Finset.sum_congr rfl
      intro P hP
      have hPprime := hallP_prime P hP
      let m := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J)
      have hPnorm2 : 2 ≤ P.absNorm := by
        obtain ⟨p, hp, -, -, hpN⟩ := prime_ideal_absNorm_prime_pow P hPprime
        exact hp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hpN)
      have hpow_iff : ∀ k : ℕ, toInt d θ v ∈ P ^ k ↔ k ≤ m := by
        intro k
        rw [← Ideal.span_singleton_le_iff_mem (P ^ k), ← Ideal.dvd_iff_le]
        change P ^ k ∣ J ↔ k ≤ m
        constructor
        · intro hdvd
          have hpk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
          have hfac_le := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hpk0 hJ0).mp hdvd
          have hfac_pk : UniqueFactorizationMonoid.normalizedFactors (P ^ k) = Multiset.replicate k P := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
            simp [Multiset.nsmul_singleton]
          rw [hfac_pk] at hfac_le
          simpa [m] using Multiset.le_iff_count.mp hfac_le P
        · intro hkm
          have hle_m : Multiset.replicate k P ≤ UniqueFactorizationMonoid.normalizedFactors J := by
            rw [Multiset.le_iff_count]
            intro Q
            by_cases hQP : Q = P
            · subst hQP; simpa [m] using hkm
            · rw [Multiset.count_replicate, if_neg (Ne.symm hQP)]; exact Nat.zero_le _
          have := Multiset.prod_dvd_prod_of_le hle_m
          rw [hJprod] at this
          simpa using this
      have hm_le_L : m ≤ L := by
        have hPm_dvd : P ^ m ∣ J := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (P ^ m)).mpr ((hpow_iff m).mpr le_rfl))
        have hpow_le : 2 ^ m ≤ N := calc
          2 ^ m ≤ P.absNorm ^ m := Nat.pow_le_pow_left hPnorm2 m
          _ = (P ^ m).absNorm := (map_pow Ideal.absNorm P m).symm
          _ ≤ J.absNorm := Nat.le_of_dvd hpos_v (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPm_dvd))
          _ ≤ N := hle_v
        exact Nat.le_log_of_pow_le (by decide) hpow_le
      have hfilter_eq : (Icc 1 L).filter (fun k => toInt d θ v ∈ P ^ k) = Icc 1 m := by
        ext k
        simp only [mem_filter, mem_Icc, hpow_iff]
        omega
      rw [← Finset.sum_filter, hfilter_eq, Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one,
        nsmul_eq_mul]
    -- Sum hexpand over v ∈ box d t and swap sums
    have htotal_eq : ∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
        ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
          (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) *
            Real.log (P.absNorm : ℝ) := by
      calc ∑ v ∈ OMA.Occupancy976.box d t,
            Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)
          = ∑ v ∈ OMA.Occupancy976.box d t, ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 :=
            Finset.sum_congr rfl hexpand
        _ = ∑ P ∈ allP, ∑ v ∈ OMA.Occupancy976.box d t, ∑ k ∈ Icc 1 L,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ P ∈ allP, ∑ k ∈ Icc 1 L, ∑ v ∈ OMA.Occupancy976.box d t,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro P _; exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro P _
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Helper: for any P ∈ allP and k ≥ 1 with P.absNorm^k ≤ N, bound occupancy / t^d
    have hocc_le_generic : ∀ P ∈ allP, ∀ k : ℕ, 1 ≤ k → P.absNorm ^ k ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box * (E₀ : ℝ) / (P.absNorm : ℝ) ^ k := by
      intro P hP k hk hPN
      have hPprime := hallP_prime P hP
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up (P ^ k) hPk0
      obtain ⟨hEbound, -⟩ := ideal_index_bounds d θ hgen hfin_adjoin (P ^ k) hPk0
      let φ := (Ideal.Quotient.mk (P ^ k)).toAddMonoidHom.comp (toInt d θ)
      let Q := Nat.card φ.range
      have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have hrad_le : (OMA.Box975.radius d Q : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
        have h1 : ((OMA.Box975.radius d Q : ℝ)) ^ d ≤ (K₀ : ℝ) * (t : ℝ) ^ d := by
          have : OMA.Box975.radius d Q ^ d ≤ N :=
            (OMA.Box975.radius_pow hd_pos).trans (hQle.trans (by rw [map_pow]; exact hPN))
          exact_mod_cast this
        have h2 : ((OMA.Box975.radius d Q : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
          rw [div_pow, div_le_iff₀ htd_pos]; exact h1
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have h3 : (OMA.Box975.radius d Q : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h2
        exact (div_le_iff₀ htR).mp h3
      have hstep1 : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ≤ (1 + Mslope) * (t : ℝ) := by
        have h1 : 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ) ≤ Mslope * (t : ℝ) := by
          calc 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)
              ≤ 2 * (C_rep : ℝ) * ((K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ)) := by gcongr
            _ = (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ))) * (t : ℝ) := by ring
            _ ≤ Mslope * (t : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) htR.le
        linarith
      have hupR : (Q : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ^ d := by
        exact_mod_cast hup t
      have hup2 : (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box / (Q : ℝ) := by
        rw [div_le_div_iff₀ htd_pos hQR]
        calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) * (Q : ℝ)
            = (Q : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) := mul_comm _ _
          _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ^ d := hupR
          _ ≤ ((1 + Mslope) * (t : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep1 d
          _ = C_box * (t : ℝ) ^ d := by rw [mul_pow]
      have hEboundR : ((P.absNorm : ℝ) ^ k) ≤ (E₀ : ℝ) * (Q : ℝ) := by
        have : P.absNorm ^ k ≤ E₀ * Q := by rw [← map_pow]; exact hEbound
        exact_mod_cast this
      have hPpos : (0 : ℝ) < (P.absNorm : ℝ) ^ k := by
        have : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)
        positivity
      refine hup2.trans ?_
      rw [div_le_div_iff₀ hQR hPpos]
      nlinarith [hCbox_nn]
    -- Sharper occupancy bound for good primes (¬ p ∣ Mbad) with P.absNorm = p and k = 1
    have hocc_le_good : ∀ P ∈ allP, ∀ p : ℕ, p.Prime → ¬ p ∣ Mbad → P.absNorm = p → p ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ 1)).card : ℝ) / (t : ℝ) ^ d ≤
          (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) / (p : ℝ) := by
      intro P hP p hp hpgood hPp hpN
      have hPprime := hallP_prime P hP
      have hP0 : P ≠ ⊥ := hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up P hP0
      obtain ⟨-, hcop_eq⟩ := ideal_index_bounds d θ hgen hfin_adjoin P hP0
      have hcop : Nat.Coprime (RingOfIntegers.exponent θ) P.absNorm := by
        rw [hPp]
        exact (hp.coprime_iff_not_dvd.mpr fun hdvd => hpgood (dvd_mul_of_dvd_right hdvd _)).symm
      have hQ_eq : Nat.card ((Ideal.Quotient.mk P).toAddMonoidHom.comp (toInt d θ)).range = p := by
        rw [hcop_eq hcop, hPp]
      have hupR : (p : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d := by
        have h1 := hup t
        rw [hQ_eq] at h1
        exact_mod_cast h1
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      let u : ℝ := 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ) / (t : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have huM : u ≤ Mslope := by
        have hrad : (OMA.Box975.radius d p : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          have h1 : ((OMA.Box975.radius d p : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
            rw [div_pow, div_le_iff₀ htd_pos]
            exact_mod_cast (OMA.Box975.radius_pow hd_pos).trans hpN
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h1
        calc u = 2 * (C_rep : ℝ) * ((OMA.Box975.radius d p : ℝ) / (t : ℝ)) := by dsimp [u]; ring
          _ ≤ 2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by gcongr
          _ ≤ Mslope := le_max_right _ _
      have hlin := one_add_pow_le_linear d Mslope u hMslope1 hu0 huM
      rw [pow_one]
      have hdiv : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d / (t : ℝ) ^ d =
          (1 + u) ^ d := by
        rw [← div_pow]; congr 1; dsimp [u]; field_simp
      rw [div_le_div_iff₀ htd_pos hpR]
      calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) * (p : ℝ)
          = (p : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) := mul_comm _ _
        _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d := hupR
        _ = (1 + u) ^ d * (t : ℝ) ^ d := by rw [← hdiv, div_mul_cancel₀ _ htd_pos.ne']
        _ ≤ (1 + (d : ℝ) * (2 * Mslope) ^ d * u) * (t : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hlin htd_pos.le
        _ = (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) * (t : ℝ) ^ d := by
            dsimp [C_lin, u]; ring
    -- Also for good primes with P.absNorm^k ≤ N, Q = P.absNorm^k (so no E₀ factor!)
    have hocc_le_good_pow : ∀ P ∈ allP, ∀ p : ℕ, p.Prime → ¬ p ∣ Mbad → (p : 𝓞 K) ∈ P →
        ∀ k : ℕ, 1 ≤ k → P.absNorm ^ k ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box / (P.absNorm : ℝ) ^ k := by
      intro P hP p hp hpgood hpP k hk hPN
      have hPprime := hallP_prime P hP
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up (P ^ k) hPk0
      obtain ⟨-, hcop_eq⟩ := ideal_index_bounds d θ hgen hfin_adjoin (P ^ k) hPk0
      have hPdvd : P.absNorm ∣ p ^ d := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
        rwa [Ideal.absNorm_span_natCast, hfinrankZ] at this
      have hcop : Nat.Coprime (RingOfIntegers.exponent θ) (P ^ k).absNorm := by
        rw [map_pow]
        have hcop_p : Nat.Coprime (RingOfIntegers.exponent θ) p :=
          (hp.coprime_iff_not_dvd.mpr fun hdvd => hpgood (dvd_mul_of_dvd_right hdvd _)).symm
        exact ((hcop_p.pow_right d).coprime_dvd_right hPdvd).pow_right k
      have hQ_eq : Nat.card ((Ideal.Quotient.mk (P ^ k)).toAddMonoidHom.comp (toInt d θ)).range = P.absNorm ^ k := by
        rw [hcop_eq hcop, map_pow]
      have hQR : (0 : ℝ) < (P.absNorm : ℝ) ^ k := by
        have : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)
        positivity
      have hrad_le : (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
        have h1 : ((OMA.Box975.radius d (P.absNorm ^ k) : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
          rw [div_pow, div_le_iff₀ htd_pos]
          exact_mod_cast (OMA.Box975.radius_pow hd_pos).trans hPN
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have h2 : (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h1
        exact (div_le_iff₀ htR).mp h2
      have hstep1 : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ≤ (1 + Mslope) * (t : ℝ) := by
        have h1 : 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) ≤ Mslope * (t : ℝ) := by
          calc 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)
              ≤ 2 * (C_rep : ℝ) * ((K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ)) := by gcongr
            _ = (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ))) * (t : ℝ) := by ring
            _ ≤ Mslope * (t : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) htR.le
        linarith
      have hupR : ((P.absNorm : ℝ) ^ k) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ^ d := by
        have h1 := hup t
        rw [hQ_eq] at h1
        exact_mod_cast h1
      rw [div_le_div_iff₀ htd_pos hQR]
      calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) * (P.absNorm : ℝ) ^ k
          = (P.absNorm : ℝ) ^ k * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) := mul_comm _ _
        _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ^ d := hupR
        _ ≤ ((1 + Mslope) * (t : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep1 d
        _ = C_box * (t : ℝ) ^ d := by rw [mul_pow]
    -- Now bound ∑ P ∈ allP, ∑ k ∈ Icc 1 L, (occ(P^k) / t^d) * log P.absNorm by grouping by rational prime p ∈ N.primesLE!
    let term (P : Ideal (𝓞 K)) : ℝ :=
      ∑ k ∈ Icc 1 L,
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d *
          Real.log (P.absNorm : ℝ)
    have hterm_nn : ∀ P, 0 ≤ term P := fun P =>
      Finset.sum_nonneg fun k _ => by have := Real.log_natCast_nonneg P.absNorm; positivity
    have hgroup : ∑ P ∈ allP, term P ≤
        ∑ p ∈ N.primesLE,
          ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset, term P :=
      sum_biUnion_le_of_nonneg _ _ term hterm_nn
    -- Note: if P.absNorm ^ k > N, then filter (toInt v ∈ P^k) is empty!
    have hempty_of_gt : ∀ P ∈ allP, ∀ k : ℕ, N < P.absNorm ^ k →
        ((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card = 0 := by
      intro P _ k hgt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hmem
      obtain ⟨hpos_v, hle_v⟩ := hnorm_le v hv
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (P ^ k)).mpr hmem)
      rw [map_pow] at hdvd
      have := (Nat.le_of_dvd hpos_v hdvd).trans hle_v
      omega
    -- Bound for each prime p ∈ N.primesLE
    have hper_prime (p : ℕ) (hpN : p ∈ N.primesLE) :
        let sP := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
        ∑ P ∈ sP, term P ≤
          if p ∣ Mbad then
            C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
          else
            OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
              (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
            C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
      intro sP
      have hp : p.Prime := Nat.prime_of_mem_primesLE hpN
      have hp_le : p ≤ N := (Nat.mem_primesLE.mp hpN).1
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hsP_card : (sP.card : ℝ) ≤ d := by
        have := card_primes_over_le (K := K) p hp
        rw [hfinrankZ] at this
        exact_mod_cast this
      have hP_in_allP : ∀ P ∈ sP, P ∈ allP := fun P hP => mem_biUnion.mpr ⟨p, hpN, hP⟩
      have hP_info : ∀ P ∈ sP, Prime P ∧ (p : 𝓞 K) ∈ P ∧ P.absNorm ∣ p ^ d ∧ p ≤ P.absNorm ∧
          Real.log (P.absNorm : ℝ) ≤ (d : ℝ) * Real.log (p : ℝ) := by
        intro P hP
        have hPm := Multiset.mem_toFinset.mp hP
        have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPm
        have hPdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPm
        have hpP : (p : 𝓞 K) ∈ P := Ideal.dvd_iff_le.mp hPdvd (Ideal.subset_span rfl)
        have hPNdvd : P.absNorm ∣ p ^ d := by
          have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
          rwa [Ideal.absNorm_span_natCast, hfinrankZ] at this
        have hPpos : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero)
        obtain ⟨q, hq, hqP, -, hqN⟩ := prime_ideal_absNorm_prime_pow P hPp
        have hqp : q = p := by
          by_contra hne
          have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
          have hbez := Nat.gcd_eq_gcd_ab p q
          rw [hcop.gcd_eq_one] at hbez
          have h1 : (1 : 𝓞 K) ∈ P := by
            have hbez' : (1 : 𝓞 K) = (p : 𝓞 K) * (Nat.gcdA p q : 𝓞 K) +
                (q : 𝓞 K) * (Nat.gcdB p q : 𝓞 K) := by
              have := congrArg (Int.castRingHom (𝓞 K)) hbez; simpa using this
            rw [hbez']
            exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hqP)
          exact (Ideal.isPrime_of_prime hPp).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
        rw [hqp] at hqN
        have hp_le_P : p ≤ P.absNorm := Nat.le_of_dvd hPpos hqN
        have hlogP : Real.log (P.absNorm : ℝ) ≤ (d : ℝ) * Real.log (p : ℝ) := by
          have hle_pd : (P.absNorm : ℝ) ≤ (p : ℝ) ^ d := by
            exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos d) hPNdvd
          calc Real.log (P.absNorm : ℝ) ≤ Real.log ((p : ℝ) ^ d) := Real.log_le_log (by exact_mod_cast hPpos) hle_pd
            _ = (d : ℝ) * Real.log (p : ℝ) := Real.log_pow _ _
        exact ⟨hPp, hpP, hPNdvd, hp_le_P, hlogP⟩
      -- Helper geometric sum ∑_{k ∈ Icc a b} (1 / r^k) ≤ 2 / r^a for r ≥ 2
      have hgeom (r : ℝ) (hr : 2 ≤ r) (a b : ℕ) :
          ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k ≤ 2 / r ^ a := by
        have hr0 : 0 < r := by linarith
        have h1 : ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k ≤ ∑ k ∈ range (b + 1), (1 / r ^ a) * (1 / r) ^ k := by
          -- Reindex k = a + j
          by_cases hab : b < a
          · rw [Icc_eq_empty (by omega)]; simp; positivity
          · push Not at hab
            have hsub : ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k = ∑ j ∈ range (b - a + 1), (1 / r ^ a) * (1 / r) ^ j := by
              apply Finset.sum_bij (fun k _ => k - a)
              · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
              · intro j hj; simp only [mem_range] at hj
                exact ⟨j + a, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk
                have hka : a ≤ k := (mem_Icc.mp hk).1
                rw [one_div_pow, one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hka]
            rw [hsub]
            exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
        have h2 : ∑ k ∈ range (b + 1), (1 / r ^ a) * (1 / r) ^ k ≤ 2 / r ^ a := by
          rw [← Finset.mul_sum, geom_sum_eq (by intro h; rw [one_div, inv_eq_one] at h; linarith)]
          have hnum : (1 / r) ^ (b + 1) - 1 ≤ 0 := by
            have : (1 / r) ^ (b + 1) ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hr0]; linarith)
            linarith
          have hden : 1 / r - 1 ≤ -(1 / 2 : ℝ) := by
            have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
            linarith
          have hq : ((1 / r) ^ (b + 1) - 1) / (1 / r - 1) ≤ 2 := by
            rw [div_le_iff_of_neg (by linarith)]
            have : 0 ≤ (1 / r) ^ (b + 1) := by positivity
            linarith
          calc (1 / r ^ a) * (((1 / r) ^ (b + 1) - 1) / (1 / r - 1))
              ≤ (1 / r ^ a) * 2 := mul_le_mul_of_nonneg_left hq (by positivity)
            _ = 2 / r ^ a := by ring
        exact h1.trans h2
      split_ifs with hbad
      · -- Bad prime p ∣ Mbad
        calc ∑ P ∈ sP, term P
            ≤ ∑ P ∈ sP, C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2 := by
              apply Finset.sum_le_sum
              intro P hP
              obtain ⟨-, -, -, hp_le_P, hlogP⟩ := hP_info P hP
              have hP2 : (2 : ℝ) ≤ P.absNorm := by
                have := hp.two_le.trans hp_le_P; exact_mod_cast this
              calc term P ≤ ∑ k ∈ Icc 1 L, (C_box * (E₀ : ℝ) / (P.absNorm : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    by_cases hPN : P.absNorm ^ k ≤ N
                    · exact mul_le_mul (hocc_le_generic P (hP_in_allP P hP) k (mem_Icc.mp hk).1 hPN)
                        hlogP (Real.log_natCast_nonneg _) (by positivity)
                    · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                      simp only [Nat.cast_zero, zero_div, zero_mul]
                      have := Real.log_natCast_nonneg p; positivity
                _ = C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * ∑ k ∈ Icc 1 L, (1 : ℝ) / (P.absNorm : ℝ) ^ k := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
                _ ≤ C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * (2 / (P.absNorm : ℝ) ^ 1) := by
                    apply mul_le_mul_of_nonneg_left (hgeom (P.absNorm : ℝ) hP2 1 L)
                    have := Real.log_natCast_nonneg p; positivity
                _ ≤ C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2 := by
                    apply mul_le_mul_of_nonneg_left _ (by have := Real.log_natCast_nonneg p; positivity)
                    rw [pow_one, div_le_iff₀ (by linarith)]
                    linarith
          _ = (sP.card : ℝ) * (C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2) := by
              apply mul_le_mul_of_nonneg_right hsP_card
              have := Real.log_natCast_nonneg p; positivity
          _ = C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) := by ring
      · -- Good prime ¬ p ∣ Mbad
        -- Split sP into deg1 (P.absNorm = p) and degGe2 (P.absNorm ≠ p, hence p^2 ≤ P.absNorm)
        let deg1 := sP.filter (fun P => P.absNorm = p)
        let degGe2 := sP.filter (fun P => P.absNorm ≠ p)
        have hdeg1_card : (deg1.card : ℝ) = OMA.RootsEuler975.rho f p := by
          have hnotM : ¬ p ∣ Mlink := fun h => hbad (dvd_mul_of_dvd_left h _)
          have hlinkp := hlink p hp hnotM
          rw [OMA.RootsEuler975.rho_apply, hlinkp]
          have hcard_eq : deg1.card = Nat.card {I : Ideal (𝓞 K) // I.absNorm = p} := by
            have hfinI : Finite {I : Ideal (𝓞 K) // I.absNorm = p} :=
              Ideal.finite_setOfPred_absNorm_eq p
            let : Fintype {I : Ideal (𝓞 K) // I.absNorm = p} := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe deg1]
            symm
            apply Fintype.card_of_bijective (f := fun I : {I : Ideal (𝓞 K) // I.absNorm = p} =>
              (⟨I.1, mem_filter.mpr ⟨by
                have hPprime : I.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (I.2.symm ▸ hp)
                have hPpr : Prime I.1 := Ideal.prime_of_isPrime (mt Ideal.absNorm_eq_zero_iff.mpr (I.2.symm ▸ hp.ne_zero)) hPprime
                have hpI : (p : 𝓞 K) ∈ I.1 := by have h := Ideal.absNorm_mem I.1; rwa [I.2] at h
                have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
                  rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
                obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0
                  hPpr.irreducible (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I.1).mpr hpI))
                exact Multiset.mem_toFinset.mpr (associated_iff_eq.mp hQass ▸ hQmem), I.2⟩⟩ : deg1))
            constructor
            · intro a b h; exact Subtype.ext (congrArg (Subtype.val : deg1 → Ideal (𝓞 K)) h)
            · intro ⟨P, hP⟩; exact ⟨⟨P, (mem_filter.mp hP).2⟩, rfl⟩
          exact_mod_cast hcard_eq
        -- For P ∈ deg1: split k = 1 and k ≥ 2
        -- For P ∈ degGe2: p^2 ≤ P.absNorm so k ≥ 1 already gives 1 / p^(2*k) ≤ 1 / p^2
        have hP_bound (P : Ideal (𝓞 K)) (hP : P ∈ sP) :
            term P ≤
              (if P.absNorm = p then
                (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))
              else 0) +
              C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
          obtain ⟨-, hpP, hPNdvd, hp_le_P, hlogP⟩ := hP_info P hP
          have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          by_cases hPp : P.absNorm = p
          · rw [if_pos hPp]
            -- Split Icc 1 L into k = 1 and Icc 2 L
            by_cases hL0 : L = 0
            · simp [term, hL0]
              have := Real.log_natCast_nonneg p; positivity
            · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
              have hsplitIcc : Icc 1 L = insert 1 (Icc 2 L) := by
                ext k; simp only [mem_Icc, mem_insert]; omega
              dsimp only [term]
              rw [hsplitIcc, Finset.sum_insert (by simp)]
              have hk1 : (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ 1)).card : ℝ) /
                    (t : ℝ) ^ d * Real.log (P.absNorm : ℝ) ≤
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) := by
                rw [hPp]
                have h := hocc_le_good P (hP_in_allP P hP) p hp hbad hPp hp_le
                have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
                linarith [show (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) / (p : ℝ) * Real.log (p : ℝ) =
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) by ring]
              have hk2 : ∑ k ∈ Icc 2 L,
                    (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) /
                      (t : ℝ) ^ d * Real.log (P.absNorm : ℝ) ≤
                  C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
                calc _ ≤ ∑ k ∈ Icc 2 L, (C_box / (p : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                      apply Finset.sum_le_sum
                      intro k hk
                      by_cases hPN : P.absNorm ^ k ≤ N
                      · have := hocc_le_good_pow P (hP_in_allP P hP) p hp hbad hpP k (by have := (mem_Icc.mp hk).1; omega) hPN
                        rw [hPp] at this
                        exact mul_le_mul this hlogP (Real.log_natCast_nonneg _) (by positivity)
                      · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                        simp only [Nat.cast_zero, zero_div, zero_mul]
                        have := Real.log_natCast_nonneg p; positivity
                  _ = C_box * (d : ℝ) * Real.log (p : ℝ) * ∑ k ∈ Icc 2 L, (1 : ℝ) / (p : ℝ) ^ k := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
                  _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := by
                      apply mul_le_mul_of_nonneg_left (hgeom (p : ℝ) hP2 2 L)
                      have := Real.log_natCast_nonneg p; positivity
                  _ = C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
              linarith
          · rw [if_neg hPp, zero_add]
            -- Here P.absNorm ∣ p^d and P.absNorm ≥ p and P.absNorm ≠ p, so p^2 ≤ P.absNorm!
            have hp2_le : (p : ℝ) ^ 2 ≤ (P.absNorm : ℝ) := by
              obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hPNdvd
              have hm2 : 2 ≤ m := by
                rcases m with _ | _ | m
                · rw [hm, pow_zero] at hp_le_P; have := hp.two_le; omega
                · rw [hm, pow_one] at hPp; exact absurd rfl hPp
                · omega
              have : p ^ 2 ≤ P.absNorm := hm ▸ Nat.pow_le_pow_right hp.pos hm2
              exact_mod_cast this
            have hP2' : (2 : ℝ) ≤ (P.absNorm : ℝ) := by
              have : 2 ≤ P.absNorm := hp.two_le.trans hp_le_P
              exact_mod_cast this
            calc term P ≤ ∑ k ∈ Icc 1 L, (C_box / (P.absNorm : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  by_cases hPN : P.absNorm ^ k ≤ N
                  · exact mul_le_mul (hocc_le_good_pow P (hP_in_allP P hP) p hp hbad hpP k (mem_Icc.mp hk).1 hPN)
                      hlogP (Real.log_natCast_nonneg _) (by positivity)
                  · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                    simp only [Nat.cast_zero, zero_div, zero_mul]
                    have := Real.log_natCast_nonneg p; positivity
              _ = C_box * (d : ℝ) * Real.log (p : ℝ) * ∑ k ∈ Icc 1 L, (1 : ℝ) / (P.absNorm : ℝ) ^ k := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
              _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (P.absNorm : ℝ) ^ 1) := by
                  apply mul_le_mul_of_nonneg_left (hgeom (P.absNorm : ℝ) hP2' 1 L)
                  have := Real.log_natCast_nonneg p; positivity
              _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := by
                  apply mul_le_mul_of_nonneg_left _ (by have := Real.log_natCast_nonneg p; positivity)
                  rw [pow_one]
                  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp2_le
              _ = C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
        calc ∑ P ∈ sP, term P
            ≤ ∑ P ∈ sP, ((if P.absNorm = p then
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))
                else 0) + C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) :=
              Finset.sum_le_sum hP_bound
          _ = (deg1.card : ℝ) * ((Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))) +
              (sP.card : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul]
          _ ≤ OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [hdeg1_card]
              have h1 : (sP.card : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤
                  (d : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_right hsP_card (by have := Real.log_natCast_nonneg p; positivity)
              linarith
    -- Now sum hper_prime over p ∈ N.primesLE
    have hsum_upper : (∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)) / (t : ℝ) ^ d ≤
        (∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) + C_err := by
      rw [htotal_eq, Finset.sum_div]
      have hrewrite : ∑ P ∈ allP, (∑ k ∈ Icc 1 L,
            (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) *
              Real.log (P.absNorm : ℝ)) / (t : ℝ) ^ d = ∑ P ∈ allP, term P := by
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hrewrite]
      refine hgroup.trans ?_
      refine (Finset.sum_le_sum hper_prime).trans ?_
      -- Split N.primesLE into p ∣ Mbad and ¬ p ∣ Mbad
      rw [← Finset.sum_filter_add_sum_filter_not N.primesLE (fun p => p ∣ Mbad)]
      have hbad_sum : ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
            (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
             else OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤ C_bad := by
        have hsub : N.primesLE.filter (fun p => p ∣ Mbad) ⊆ Mbad.primeFactors := by
          intro p hp
          obtain ⟨hpN, hpd⟩ := mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpN, hpd, hMbad_pos.ne'⟩
        calc ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
              (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
               else OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                  (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
                C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)))
            = ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
                C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) :=
              Finset.sum_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)
          _ ≤ ∑ p ∈ Mbad.primeFactors,
                C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
                have := Real.log_natCast_nonneg p; positivity)
          _ = C_bad := by dsimp [C_bad]; rw [Finset.mul_sum]
      have hgood_sum : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
            (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) else
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤
          (∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) +
            C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) + C_hi := by
        have heq_good : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) else
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                  (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
                C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) =
            (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) +
            (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ)) +
            (C_box * (d : ℝ) * (d : ℝ) * 2) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p hp
          rw [if_neg (mem_filter.mp hp).2]
          ring
        rw [heq_good]
        have h1 : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤
            ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p _ _ => by simp only [OMA.RootsEuler975.rho_apply]; have := Real.log_natCast_nonneg p; positivity)
        have h2 : (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ)) ≤
            C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          have hrho_le : ∀ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p ≤ (d : ℝ) := by
            intro p hp
            obtain ⟨hpN, hnd⟩ := mem_filter.mp hp
            have hpp := Nat.prime_of_mem_primesLE hpN
            have hnotM : ¬ p ∣ Mlink := fun h => hnd (dvd_mul_of_dvd_left h _)
            have hlinkp := hlink p hpp hnotM
            rw [OMA.RootsEuler975.rho_apply, hlinkp]
            -- Count of norm-p ideals ≤ card of normalizedFactors (span {p}) ≤ d
            have hcard_le : Nat.card {I : Ideal (𝓞 K) // I.absNorm = p} ≤ d := by
              have hfinI : Finite {I : Ideal (𝓞 K) // I.absNorm = p} :=
                Ideal.finite_setOfPred_absNorm_eq p
              let : Fintype {I : Ideal (𝓞 K) // I.absNorm = p} := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card]
              have hle_c := card_primes_over_le (K := K) p hpp
              rw [hfinrankZ] at hle_c
              refine le_trans ?_ hle_c
              rw [← Fintype.card_coe]
              apply Fintype.card_le_of_injective (fun I : {I : Ideal (𝓞 K) // I.absNorm = p} =>
                (⟨I.1, by
                  have hPprime : I.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (I.2.symm ▸ hpp)
                  have hPpr : Prime I.1 := Ideal.prime_of_isPrime (mt Ideal.absNorm_eq_zero_iff.mpr (I.2.symm ▸ hpp.ne_zero)) hPprime
                  have hpI : (p : 𝓞 K) ∈ I.1 := by have h := Ideal.absNorm_mem I.1; rwa [I.2] at h
                  have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hpp.ne_zero
                  obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0
                    hPpr.irreducible (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I.1).mpr hpI))
                  exact Multiset.mem_toFinset.mpr (associated_iff_eq.mp hQass ▸ hQmem)⟩ :
                    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset))
              intro a b h
              exact Subtype.ext (congrArg (Subtype.val :
                ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset) → Ideal (𝓞 K)) h)
            exact_mod_cast hcard_le
          have hsum_wt : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) ≤
              A_wt * (N : ℝ) ^ (1 / (d : ℝ)) := by
            calc _ ≤ ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                  (d : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) :=
                  Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hrho_le p hp) (div_nonneg (Real.log_natCast_nonneg p) (by positivity)))
                    (Nat.cast_nonneg _)
              _ ≤ ∑ p ∈ N.primesLE, (d : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                    (fun p _ _ => by have := Real.log_natCast_nonneg p; positivity)
              _ ≤ A_wt * (N : ℝ) ^ (1 / (d : ℝ)) := hwt N
          have hNrpow : (N : ℝ) ^ (1 / (d : ℝ)) = (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            dsimp [N]
            rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (t : ℝ) d, ← Real.rpow_mul htR.le, mul_one_div_cancel hdR, Real.rpow_one]
          calc (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ))
              ≤ (C_lin / (t : ℝ)) * (A_wt * (N : ℝ) ^ (1 / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_wt (by positivity)
            _ = C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by rw [hNrpow]; field_simp
        have h3 : (C_box * (d : ℝ) * (d : ℝ) * 2) *
              (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad), Real.log (p : ℝ) / ((p : ℝ) ^ 2)) ≤ C_hi := by
          dsimp [C_hi, S_p2]
          exact mul_le_mul_of_nonneg_left
            (hsum_p2.sum_le_tsum _ fun p _ => div_nonneg (Real.log_natCast_nonneg p) (by positivity))
            (by positivity)
        linarith
      exact (add_le_add hbad_sum hgood_sum).trans_eq (by dsimp [C_err]; ring)
    -- Combine Way 1 (hlow) and Way 2 (hsum_upper)
    have hlow_div : (d : ℝ) * Real.log (t : ℝ) - C₁ ≤
        (∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)) / (t : ℝ) ^ d := by
      rw [le_div_iff₀ htd_pos, mul_comm]
      exact hlow t ht
    have hlogN : Real.log (N : ℝ) = Real.log (K₀ : ℝ) + (d : ℝ) * Real.log (t : ℝ) := by
      dsimp [N]
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith
  -- Transfer from K₀ * t^d to arbitrary large N
  refine ⟨C_tot, ?_⟩
  filter_upwards [eventually_ge_atTop (K₀ * (4 * d + 2) ^ d)] with N hN
  -- Choose t := radius d (N / K₀), so K₀ * t^d ≤ N < K₀ * (t + 1)^d ≤ 2^d * K₀ * t^d
  let t := OMA.Box975.radius d (N / K₀)
  have ht_ge : 4 * d + 2 ≤ t := by
    apply Nat.le_findGreatest
    · exact (le_self_pow₀ (by omega : 1 ≤ 4 * d + 2) hd_pos.ne').trans
        ((Nat.le_div_iff_mul_le hK₀_pos).mpr (by simpa [mul_comm] using hN))
    · exact (Nat.le_div_iff_mul_le hK₀_pos).mpr (by simpa [mul_comm] using hN)
  have ht_pos : 0 < t := by omega
  have hle_N : K₀ * t ^ d ≤ N := by
    have := OMA.Box975.radius_pow (d := d) (q := N / K₀) hd_pos
    have h1 := Nat.mul_le_mul_left K₀ this
    exact h1.trans (Nat.mul_div_le N K₀)
  have hlt_succ : N < K₀ * (t + 1) ^ d := by
    have h1 : N / K₀ < (t + 1) ^ d := OMA.Box975.lt_succ_radius_pow (q := N / K₀) hd_pos
    have h2 : N / K₀ + 1 ≤ (t + 1) ^ d := h1
    have h3 : N < K₀ * (N / K₀ + 1) := by
      have := Nat.lt_mul_div_succ N hK₀_pos
      linarith
    exact h3.trans_le (Nat.mul_le_mul_left K₀ h2)
  have hle_2d : (N : ℝ) ≤ (2 : ℝ) ^ d * ((K₀ * t ^ d : ℕ) : ℝ) := by
    have h1 : (t + 1) ^ d ≤ (2 * t) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : N ≤ 2 ^ d * (K₀ * t ^ d) := by
      calc N ≤ K₀ * (t + 1) ^ d := hlt_succ.le
        _ ≤ K₀ * (2 * t) ^ d := Nat.mul_le_mul_left K₀ h1
        _ = 2 ^ d * (K₀ * t ^ d) := by rw [mul_pow]; ring
    exact_mod_cast h2
  have hlog_cmp : Real.log (N : ℝ) ≤ Real.log ((K₀ * t ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 2 := by
    have hpos1 : (0 : ℝ) < ((K₀ * t ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK₀_pos (pow_pos ht_pos d)
    have hposN : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hpos1 (by exact_mod_cast hle_N)
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ d * ((K₀ * t ^ d : ℕ) : ℝ)) :=
          Real.log_le_log hposN hle_2d
      _ = Real.log ((K₀ * t ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) hpos1.ne', Real.log_pow, add_comm]
  have hmono : ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hle_N)
      (fun p _ _ => by simp only [OMA.RootsEuler975.rho_apply]; have := Real.log_natCast_nonneg p; positivity)
  have hc := hcore t ht_ge
  calc Real.log (N : ℝ) - C_tot
      ≤ Real.log ((K₀ * t ^ d : ℕ) : ℝ) - (C₁ + Real.log (K₀ : ℝ) + C_err) := by
        dsimp [C_tot]; linarith
    _ ≤ ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := hc
    _ ≤ ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := hmono

end OMA.MertensLower976
end

namespace OMA.BatemanHorn
open Filter Finset
open scoped Topology

/-- Abel summation with bounded partial sums and a decreasing weight. -/
private theorem bh_abel {a b : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n : ℕ, |∑ i ∈ range n, a i| ≤ M)
    (hb : Antitone b) (hb₀ : ∀ n, 0 ≤ b n)
    (hbt : Tendsto b atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ range (n + 1), b i * a i) atTop (𝓝 L) := by
  let A (n : ℕ) := ∑ i ∈ range n, a i
  have hd (n : ℕ) : 0 ≤ b n - b (n + 1) := sub_nonneg.mpr (hb (Nat.le_succ n))
  have hs : Summable (fun n => b n - b (n + 1)) := by
    refine summable_of_sum_range_le hd (c := b 0) fun n => ?_
    rw [Finset.sum_range_sub']
    linarith [hb₀ n]
  let d (n : ℕ) := (b n - b (n + 1)) * A (n + 1)
  have ds : Summable d := by
    apply (hs.mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, show d n = (b n - b (n + 1)) * A (n + 1) from rfl,
      abs_mul, abs_of_nonneg (hd n), mul_comm M]
    exact mul_le_mul_of_nonneg_left (ha (n + 1)) (hd n)
  have ht : Tendsto (fun n => b n * A (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (g := fun n => b n * M)
    · intro n
      rw [abs_mul, abs_of_nonneg (hb₀ n)]
      exact mul_le_mul_of_nonneg_left (ha (n + 1)) (hb₀ n)
    · simpa only [zero_mul] using hbt.mul_const M
  refine ⟨∑' n, d n, ?_⟩
  have ht' := ht.add ds.hasSum.tendsto_sum_nat
  rw [zero_add] at ht'
  refine ht'.congr fun n => ?_
  have hneg (i : ℕ) : -d i = (b (i + 1) - b i) * A (i + 1) := by
    dsimp [d]
    rw [← neg_mul, neg_sub]
  change b n * A (n + 1) + (∑ i ∈ range n, d i) = _
  rw [← sub_neg_eq_add, ← sum_neg_distrib]
  simpa only [smul_eq_mul, add_tsub_cancel_right, hneg, A] using
    (Finset.sum_range_by_parts b a (n + 1)).symm

private theorem bh_bound {a : ℕ → ℝ} {M : ℝ} (hM : ∀ᶠ n in atTop, |a n| ≤ M) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ n, |a n| ≤ M' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  refine ⟨max M 0 + ∑ n ∈ range N, |a n|, by positivity, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  · exact (single_le_sum (fun i _ => abs_nonneg (a i)) (mem_range.mpr (lt_of_not_ge hn))).trans
      (le_add_of_nonneg_left (le_max_right _ _))

private theorem bh_log_error {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  have hu : |u| < 1 := by rw [abs_of_nonneg h₀]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hu 1
  norm_num [abs_of_nonneg h₀] at h
  have hp : 0 < 1 - u := by linarith
  have hsq : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
  rw [add_comm]
  exact h.trans ((div_le_iff₀ hp).2 (by nlinarith only [hsq]))
end OMA.BatemanHorn

namespace OMA.BatemanHorn
open Polynomial Filter Finset OMA.S_mo_214873 OMA.RootsEuler975

private theorem resultant_ne_zero_of_distinct {g h : ℤ[X]} (hg : Irreducible g) (hh : Irreducible h)
    (hd : g.natDegree ≠ 0) (hgl : 0 < g.leadingCoeff) (hhl : 0 < h.leadingCoeff)
    (hne : g ≠ h) : g.resultant h ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have prim : g.IsPrimitive := hg.isPrimitive hd
  have hgi : Irreducible (g.map φ) := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp hg
  have hcop : IsCoprime (g.map φ) (h.map φ) := by
    refine (hgi.isCoprime_or_dvd _).resolve_right fun hdvd => hne ?_
    have hdiv := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g h prim).mpr hdvd
    obtain ⟨u, hu⟩ := hg.associated_of_dvd hh hdiv
    obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp (Units.isUnit u)
    rw [← he] at hu
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · simpa using hu
    · have hneg : -g = h := by simpa using hu
      have hl := congrArg Polynomial.leadingCoeff hneg
      rw [Polynomial.leadingCoeff_neg] at hl
      omega
  have hn := Polynomial.resultant_ne_zero _ _ hcop
  intro hz
  apply hn
  rw [natDegree_map_eq_of_injective Int.cast_injective,
    natDegree_map_eq_of_injective Int.cast_injective, resultant_map_map, hz, map_zero]

private theorem rootCount_eq_sum {m : ℕ} (f : Fin m → ℤ[X]) (hf : Function.Injective f)
    (hi : ∀ i, Irreducible (f i)) (hd : ∀ i, 0 < (f i).natDegree)
    (hl : ∀ i, 0 < (f i).leadingCoeff) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (rootCount f p : ℝ) = ∑ i, rho (f i) p := by
  classical
  let D (i j : Fin m) := ((f i).resultant (f j)).natAbs
  let B := ∑ i, ∑ j, D i j
  filter_upwards [eventually_ge_atTop (B + 1)] with p hp pp
  let R (i : Fin m) := (range p).filter (fun n : ℕ => (p : ℤ) ∣ (f i).eval (n : ℤ))
  have huni : (range p).filter (fun n : ℕ => (p : ℤ) ∣ ∏ i, (f i).eval (n : ℤ)) =
      univ.biUnion R := by
    ext n
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, R]
    rw [(Nat.prime_iff_prime_int.mp pp).dvd_finsetProd_iff]
    simp only [mem_univ, true_and]
    exact ⟨fun ⟨hn, i, hi⟩ => ⟨i, hn, hi⟩, fun ⟨i, hn, hi⟩ => ⟨hn, i, hi⟩⟩
  have hdis : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply disjoint_left.2
    intro n hni hnj
    have hr := resultant_ne_zero_of_distinct (hi i) (hi j) (hd i).ne'
      (hl i) (hl j) (fun h => hij (hf h))
    obtain ⟨a, b, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant (f i) (f j)
      le_rfl le_rfl (Or.inl (hd i).ne')
    have heval : (f i).eval (n : ℤ) * a.eval (n : ℤ) +
        (f j).eval (n : ℤ) * b.eval (n : ℤ) = (f i).resultant (f j) := by
      simpa using congrArg (fun P : ℤ[X] => P.eval (n : ℤ)) he
    have hdiv : (p : ℤ) ∣ (f i).resultant (f j) := heval ▸
      dvd_add (dvd_mul_of_dvd_left (mem_filter.mp hni).2 _)
        (dvd_mul_of_dvd_left (mem_filter.mp hnj).2 _)
    have hle : p ≤ D i j := Nat.le_of_dvd (Int.natAbs_pos.mpr hr)
      (Int.natCast_dvd.mp hdiv)
    have hD : D i j ≤ B := (single_le_sum (fun j (_ : j ∈ univ) => Nat.zero_le (D i j))
      (mem_univ j)).trans (single_le_sum (fun k (_ : k ∈ univ) =>
        Nat.zero_le (∑ l, D k l)) (mem_univ i))
    omega
  rw [rootCount, huni, card_biUnion hdis, Nat.cast_sum]
  simp only [rho_apply, Nat.count_eq_card_filter_range, R]

private theorem rootCount_uniform {m : ℕ} (f : Fin m → ℤ[X]) (hf : ∀ i, Irreducible (f i)) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → rootCount f p ≤ B := by
  let g : ℤ[X] := ∏ i, f i
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hf i).ne_zero
  have hgl : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  refine ⟨max g.natDegree g.leadingCoeff.natAbs, fun p hp => ?_⟩
  by_cases h : (p : ℤ) ∣ g.leadingCoeff
  · have hd : p ≤ g.leadingCoeff.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hgl) (Int.natCast_dvd.mp h)
    exact ((card_filter_le _ _).trans (by simp)).trans (hd.trans (le_max_right _ _))
  · have he : (rootCount f p : ℝ) = rho g p := by
      rw [rootCount, rho_apply, Nat.count_eq_card_filter_range]
      congr 2
      simp [g, Polynomial.eval_prod]
    have hdeg := prime_le_degree_of_not_dvd g p hp h
    rw [← he] at hdeg
    exact (by exact_mod_cast hdeg : rootCount f p ≤ g.natDegree).trans (le_max_left _ _)

private theorem rho_X (p : ℕ) (hp : p.Prime) : rho (X : ℤ[X]) p = 1 := by
  rw [rho_apply, Nat.count_eq_card_filter_range]
  have h : (range p).filter (fun n : ℕ => (p : ℤ) ∣ (X : ℤ[X]).eval (n : ℤ)) = {0} := by
    ext n
    simp only [mem_filter, mem_range, eval_X, Int.natCast_dvd_natCast, mem_singleton]
    exact ⟨fun ⟨hn, hdiv⟩ => Nat.eq_zero_of_dvd_of_lt hdiv hn,
      fun hn => hn ▸ ⟨hp.pos, dvd_zero _⟩⟩
  rw [h, card_singleton, Nat.cast_one]

end OMA.BatemanHorn

namespace OMA.BatemanHorn
open Polynomial Filter Finset OMA.S_mo_214873 OMA.RootsEuler975
open scoped Topology

private noncomputable def weight (p : ℕ) : ℝ := Real.log (p : ℝ) / (p : ℝ)

private theorem rho_mertens (g : ℤ[X]) (hg : Irreducible g) (hd : 0 < g.natDegree) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(∑ p ∈ n.primesLE, rho g p * weight p) - Real.log n| ≤ C := by
  obtain ⟨U, hU⟩ := OMA.Sharp976.close g hg hd (OMA.Average976.averaged g hg hd)
  obtain ⟨L, hL⟩ := OMA.MertensLower976.mertens_rho_lower g hg hd
  refine ⟨max U L, ?_⟩
  filter_upwards [hU, hL] with n hu hl
  change (∑ p ∈ n.primesLE, rho g p * weight p) ≤ Real.log n + U at hu
  change Real.log n - L ≤ ∑ p ∈ n.primesLE, rho g p * weight p at hl
  exact abs_le.2 ⟨by linarith [le_max_right U L], by linarith [le_max_left U L]⟩

private theorem rho_cancellation (g : ℤ[X]) (hg : Irreducible g) (hd : 0 < g.natDegree) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |∑ p ∈ n.primesLE, (1 - rho g p) * weight p| ≤ M := by
  obtain ⟨C, hC⟩ := rho_mertens g hg hd
  obtain ⟨D, hD⟩ := rho_mertens (X : ℤ[X]) irreducible_X (by simp)
  apply bh_bound (M := D + C)
  filter_upwards [hC,hD] with n hc he
  have hx : (∑ p ∈ n.primesLE, rho (X : ℤ[X]) p * weight p) =
      ∑ p ∈ n.primesLE, weight p := by
    exact sum_congr rfl fun p hp => by rw [rho_X p (Nat.prime_of_mem_primesLE hp), one_mul]
  rw [hx] at he
  simp only [sub_mul, one_mul, sum_sub_distrib]
  calc
    _ = |((∑ p ∈ n.primesLE, weight p) - Real.log n) -
        ((∑ p ∈ n.primesLE, rho g p * weight p) - Real.log n)| := by
          congr 1
          ring
    _ ≤ |(∑ p ∈ n.primesLE, weight p) - Real.log n| +
        |(∑ p ∈ n.primesLE, rho g p * weight p) - Real.log n| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le ((∑ p ∈ n.primesLE, weight p) - Real.log n) 0
          ((∑ p ∈ n.primesLE, rho g p * weight p) - Real.log n))
    _ ≤ _ := add_le_add he hc

private theorem rootCount_cancellation {m : ℕ} (f : Fin m → ℤ[X])
    (hf : Function.Injective f) (hi : ∀ i, Irreducible (f i))
    (hd : ∀ i, 0 < (f i).natDegree) (hl : ∀ i, 0 < (f i).leadingCoeff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      |∑ p ∈ n.primesLE, ((m : ℝ) - rootCount f p) * weight p| ≤ M := by
  classical
  choose M hM using fun i => rho_cancellation (f i) (hi i) (hd i)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (rootCount_eq_sum f hf hi hd hl)
  let e (p : ℕ) := ((∑ i, rho (f i) p) - rootCount f p) * weight p
  have hz (p : ℕ) (hp : p.Prime) (hb : B ≤ p) : e p = 0 := by
    change ((∑ i, rho (f i) p) - rootCount f p) * weight p = 0
    rw [hB p hb hp, sub_self, zero_mul]
  let E := ∑ p ∈ range B, |e p|
  refine ⟨(∑ i, M i) + E, add_nonneg (sum_nonneg fun i _ => (hM i).1) (by positivity), fun n => ?_⟩
  have eBound : |∑ p ∈ n.primesLE, e p| ≤ E := by
    calc
      _ ≤ ∑ p ∈ n.primesLE, |e p| := abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ n.primesLE.filter (· < B), |e p| := by
        symm
        apply sum_subset (filter_subset _ _)
        intro p hp hpf
        have hbp : B ≤ p := le_of_not_gt fun h => hpf (mem_filter.2 ⟨hp, h⟩)
        rw [hz p (Nat.prime_of_mem_primesLE hp) hbp, abs_zero]
      _ ≤ E := sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.2 (mem_filter.1 hp).2)
        (fun p _ _ => abs_nonneg _)
  have he (p : ℕ) : ((m : ℝ) - rootCount f p) * weight p =
      (∑ i, (1 - rho (f i) p) * weight p) + e p := by
    rw [← sum_mul, sum_sub_distrib]
    simp [e]
    ring
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (s := n.primesLE)]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (hM i).2 n)) eBound)

private theorem rootCount_first_order {m : ℕ} (f : Fin m → ℤ[X])
    (hf : Function.Injective f) (hi : ∀ i, Irreducible (f i))
    (hd : ∀ i, 0 < (f i).natDegree) (hl : ∀ i, 0 < (f i).leadingCoeff) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ p ∈ n.primesLE,
      ((m : ℝ) - rootCount f p) / (p : ℝ)) atTop (𝓝 L) := by
  obtain ⟨M, hM, hbound⟩ := rootCount_cancellation f hf hi hd hl
  let a (p : ℕ) := if p.Prime then ((m : ℝ) - rootCount f p) * weight p else 0
  let b (p : ℕ) := (Real.log (max 2 p : ℕ))⁻¹
  have hA (n : ℕ) : |∑ i ∈ range n, a i| ≤ M := by
    cases n with
    | zero => simpa using hM
    | succ n =>
      calc
        _ = |∑ p ∈ n.primesLE, ((m : ℝ) - rootCount f p) * weight p| := by
          rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
        _ ≤ _ := hbound n
  have hpos (p : ℕ) : 0 < Real.log (max 2 p : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max 2 p by omega))
  have hb : Antitone b := by
    intro x y hxy
    exact inv_anti₀ (hpos x) (Real.log_le_log (by positivity)
      (by exact_mod_cast max_le_max le_rfl hxy))
  have hbt : Tendsto b atTop (𝓝 0) := by
    have hm : Tendsto (fun p : ℕ => ((max 2 p : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun p => by exact_mod_cast le_max_right 2 p) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hm)
  obtain ⟨L,hL⟩ := bh_abel hA hb (fun p => inv_nonneg.mpr (hpos p).le) hbt
  refine ⟨L, hL.congr fun n => ?_⟩
  rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · have hn : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [a, if_pos hp, b, max_eq_right hp.two_le, weight]
    field_simp
  · simp [a, hp]

private noncomputable def localFactor {m : ℕ} (f : Fin m → ℤ[X]) (p : ℕ) : ℝ :=
  ((1 - 1 / (p : ℝ)) ^ m)⁻¹ * (1 - (rootCount f p : ℝ) / p)

private theorem prime_factor_base_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith)).2 (by linarith))

private theorem factor_pos {m : ℕ} {f : Fin m → ℤ[X]} {p : ℕ}
    (hp : p.Prime) (h : rootCount f p < p) : 0 < localFactor f p := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hroot : 0 < 1 - (rootCount f p : ℝ) / p :=
    sub_pos.mpr ((div_lt_one hp₀).2 (by exact_mod_cast h))
  exact mul_pos (inv_pos.mpr (pow_pos (prime_factor_base_pos hp) _)) hroot

private theorem factor_log {m : ℕ} {f : Fin m → ℤ[X]} {p : ℕ}
    (hp : p.Prime) (h : rootCount f p < p) :
    Real.log (localFactor f p) = Real.log (1 - (rootCount f p : ℝ) / p) -
      (m : ℝ) * Real.log (1 - 1 / (p : ℝ)) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hroot : 0 < 1 - (rootCount f p : ℝ) / p :=
    sub_pos.mpr ((div_lt_one hp₀).2 (by exact_mod_cast h))
  rw [localFactor, Real.log_mul (inv_ne_zero (pow_ne_zero _ (prime_factor_base_pos hp).ne')) hroot.ne',
    Real.log_inv, Real.log_pow]
  ring

private noncomputable def logError {m : ℕ} (f : Fin m → ℤ[X]) (p : ℕ) : ℝ :=
  if p.Prime then Real.log (localFactor f p) - ((m : ℝ) - rootCount f p) / (p : ℝ) else 0

private theorem logError_summable {m : ℕ} (f : Fin m → ℤ[X])
    (hi : ∀ i, Irreducible (f i)) (hp₀ : ∀ p : ℕ, p.Prime → rootCount f p < p) :
    Summable (logError f) := by
  obtain ⟨B, hB⟩ := rootCount_uniform f hi
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by decide)
  apply (hs.mul_left (2 * ((B : ℝ) ^ 2 + m))).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (2 * B)] with p hpB
  by_cases hp : p.Prime
  · have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp₀' : (0 : ℝ) < p := by linarith
    have hBp : 2 * (B : ℝ) ≤ p := by exact_mod_cast hpB
    have hrB : (rootCount f p : ℝ) ≤ B := by exact_mod_cast hB p hp
    let u : ℝ := (rootCount f p : ℝ) / p
    let v : ℝ := 1 / (p : ℝ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hu' : u ≤ 1 / 2 := (div_le_iff₀ hp₀').2 (by linarith)
    have hv' : v ≤ 1 / 2 := (div_le_iff₀ hp₀').2 (by linarith)
    have hle : u ≤ (B : ℝ) / p := div_le_div_of_nonneg_right hrB hp₀'.le
    rw [Real.norm_eq_abs, logError, if_pos hp, factor_log hp (hp₀ p hp)]
    change |Real.log (1 - u) - (m : ℝ) * Real.log (1 - v) -
        ((m : ℝ) - rootCount f p) / (p : ℝ)| ≤ _
    have he : Real.log (1 - u) - (m : ℝ) * Real.log (1 - v) -
        ((m : ℝ) - rootCount f p) / (p : ℝ) =
        (Real.log (1 - u) + u) - (m : ℝ) * (Real.log (1 - v) + v) := by
      dsimp [u, v]
      ring
    calc
      _ = |(Real.log (1 - u) + u) - (m : ℝ) * (Real.log (1 - v) + v)| := by rw [he]
      _ ≤ |Real.log (1 - u) + u| + (m : ℝ) * |Real.log (1 - v) + v| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using
          (abs_sub_le (Real.log (1 - u) + u) 0 ((m : ℝ) * (Real.log (1 - v) + v)))
      _ ≤ 2 * ((B : ℝ) / p) ^ 2 + (m : ℝ) * (2 * v ^ 2) := by
        have hpow : u ^ 2 ≤ ((B : ℝ) / p) ^ 2 := pow_le_pow_left₀ hu hle _
        exact add_le_add ((bh_log_error hu hu').trans (by linarith))
          (mul_le_mul_of_nonneg_left (bh_log_error hv hv') (by positivity))
      _ = _ := by dsimp [v]; ring
  · simp only [logError, if_neg hp, norm_zero]
    positivity

end OMA.BatemanHorn

open Polynomial Filter Finset OMA.S_mo_214873 OMA.BatemanHorn
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214873.main := by
  intro m f hf hi hd hl hp₀
  obtain ⟨L, hL⟩ := rootCount_first_order f hf hi hd hl
  have hs := (logError_summable f hi hp₀).hasSum.tendsto_sum_nat
  have ht := hL.add (hs.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id))
  have htLog : Tendsto (fun n => Real.log (partialProduct f n)) atTop
      (𝓝 (L + ∑' p, logError f p)) := by
    refine ht.congr fun n => ?_
    change (∑ p ∈ n.primesLE, ((m : ℝ) - rootCount f p) / (p : ℝ)) +
      (∑ p ∈ range (n + 1), logError f p) = Real.log (partialProduct f n)
    have he : (∑ p ∈ range (n + 1), logError f p) =
        ∑ p ∈ n.primesLE, (Real.log (localFactor f p) - ((m : ℝ) - rootCount f p) / (p : ℝ)) := by
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
      rfl
    rw [he, ← Finset.sum_add_distrib]
    simp only [add_sub_cancel]
    symm
    exact Real.log_prod fun p hp => (factor_pos (mem_filter.1 hp).2 (hp₀ p (mem_filter.1 hp).2)).ne'
  refine ⟨Real.exp (L + ∑' p, logError f p), Real.exp_pos _, ?_⟩
  refine (Real.continuous_exp.continuousAt.tendsto.comp htLog).congr fun n => ?_
  apply Real.exp_log
  exact Finset.prod_pos fun p hp => factor_pos (mem_filter.1 hp).2 (hp₀ p (mem_filter.1 hp).2)
