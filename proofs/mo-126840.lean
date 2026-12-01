import OMAStatements.S_mo_126840
import Mathlib

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Polynomial
open MvPowerSeries

noncomputable section

namespace Mo126840

local instance : UniformSpace ℚ := ⊥
local instance : DiscreteUniformity ℚ := ⟨rfl⟩

/- The inner series use the variable t, and the outer series use s. -/
private abbrev B := PowerSeries ℚ
private abbrev D := PowerSeries B

private lemma polyToSeries (p : ℚ[X]) : algebraMap ℚ[X] B p = (p : B) := by
  rw [PowerSeries.algebraMap_apply']
  simp

/- Binary coefficient sequences outnumber the series algebraic over the polynomial ring. -/
private lemma exists_transcendental : ∃ f : B, Transcendental ℚ[X] f := by
  classical
  have : Module.IsTorsionFree ℚ[X] B :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun p f h => by
      rw [Algebra.smul_def, polyToSeries, mul_eq_zero] at h
      exact h.imp (fun hp => (Polynomial.coe_injective ℚ) (by simpa using hp)) id
  have : Countable ℚ[X] :=
    (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsupp_injective (R := ℚ))).countable
  by_contra! h
  have hc : Set.Countable {f : B | IsAlgebraic ℚ[X] f} := Algebraic.countable _ _
  let encode : Set ℕ → B := fun S => PowerSeries.mk fun n => if n ∈ S then 1 else 0
  have he : Function.Injective encode := by
    intro S T he
    ext n
    have hh := congrArg (PowerSeries.coeff (R := ℚ) n) he
    change (PowerSeries.coeff n) (PowerSeries.mk (fun n => if n ∈ S then 1 else 0)) =
      (PowerSeries.coeff n) (PowerSeries.mk (fun n => if n ∈ T then 1 else 0)) at hh
    simp only [PowerSeries.coeff_mk] at hh
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all
  let e : Set ℕ → {f : B | IsAlgebraic ℚ[X] f} := fun S =>
    ⟨encode S, not_not.mp (h (encode S))⟩
  have : Countable {f : B | IsAlgebraic ℚ[X] f} := hc
  have : Countable (Set ℕ) := Function.Injective.countable (f := e)
    (fun _ _ hst => he (congrArg Subtype.val hst))
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective g hg

private def points (f : B) : Fin 3 → D :=
  ![PowerSeries.X, PowerSeries.X * PowerSeries.C PowerSeries.X,
    PowerSeries.X * PowerSeries.C f]

private lemma points_hasEval (f : B) : HasEval (points f) := by
  have hC : ∀ i, PowerSeries.constantCoeff (points f i) = 0 := by
    intro i
    fin_cases i <;> simp [points]
  exact ⟨fun i => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hC i),
    by simp [Filter.cofinite_eq_bot]⟩

private lemma prod_points (f : B) (d : Fin 3 →₀ ℕ) :
    (d.prod fun i n => points f i ^ n) =
      PowerSeries.C ((PowerSeries.X : B) ^ d 1 * f ^ d 2) * PowerSeries.X ^ d.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
    Finsupp.degree_eq_sum, Fin.sum_univ_three]
  let s : D := PowerSeries.X
  let t : B := PowerSeries.X
  change s ^ d 0 * (s * PowerSeries.C t) ^ d 1 * (s * PowerSeries.C f) ^ d 2 =
    PowerSeries.C (t ^ d 1 * f ^ d 2) * s ^ (d 0 + d 1 + d 2)
  rw [mul_pow, mul_pow, ← mul_assoc (s ^ d 0) (s ^ d 1),
    mul_mul_mul_comm (s ^ d 0 * s ^ d 1), ← pow_add, ← pow_add,
    ← map_pow, ← map_pow, ← map_mul, mul_comm]

/- At each total degree, the exponents of y and z determine that of x.
   They index the coefficients of a polynomial in t and a second indeterminate. -/
private def homogeneous (p : MvPowerSeries (Fin 3) ℚ) (n : ℕ) : Polynomial ℚ[X] :=
  ∑ d ∈ (Finsupp.finite_of_degree_eq (σ := Fin 3) n).toFinset,
    Polynomial.monomial (d 2) (Polynomial.monomial (d 1) (coeff d p))

private lemma coeff_points (f : B) (p : MvPowerSeries (Fin 3) ℚ) (n : ℕ) :
    PowerSeries.coeff n (aeval (points_hasEval f) p) = Polynomial.aeval f (homogeneous p n) := by
  classical
  have hs := (hasSum_aeval (points_hasEval f) p).map (PowerSeries.coeff (R := B) n)
    (PowerSeries.WithPiTopology.continuous_coeff B n)
  simp only [Function.comp_def, PowerSeries.coeff_smul, prod_points, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow] at hs
  have hz : ∀ d ∉ (Finsupp.finite_of_degree_eq (σ := Fin 3) n).toFinset,
      coeff d p • ((PowerSeries.X ^ d 1 * f ^ d 2) * (if n = d.degree then 1 else 0)) = 0 := by
    intro d hd
    have hne : n ≠ d.degree := by
      simpa [eq_comm] using hd
    simp [hne]
  rw [hs.unique (hasSum_sum_of_ne_finset_zero hz), homogeneous, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : n = d.degree := by simpa [eq_comm] using hd
  simp only [hdeg, ite_true, mul_one, Polynomial.aeval_monomial, polyToSeries, Polynomial.coe_monomial]
  rw [PowerSeries.monomial_eq_C_mul_X_pow, Algebra.smul_def, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply, mul_assoc]

private lemma points_injective {f : B} (hf : Transcendental ℚ[X] f) :
    Function.Injective (aeval (R := ℚ) (points_hasEval f)) := by
  classical
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply (RingHom.ker_eq_bot_iff_eq_zero _).mpr
  intro p hp
  ext d
  rw [map_zero]
  let n := d.degree
  have h : homogeneous p n = 0 := (transcendental_iff_injective.mp hf)
    (by simpa [hp] using (coeff_points f p n).symm)
  have hc := congrArg
    (fun H : Polynomial ℚ[X] => (H.coeff (d 2)).coeff (d 1)) h
  simp only [homogeneous, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d] at hc
  · simpa [Polynomial.coeff_monomial] using hc
  · intro j hj hne
    have hdeg : j.degree = d.degree := by simpa [n] using hj
    have hcoords : j 2 ≠ d 2 ∨ j 1 ≠ d 1 := by
      by_contra! he
      apply hne
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_three,
        Fin.sum_univ_three] at hdeg
      ext i
      fin_cases i
      · change j 0 = d 0
        omega
      · exact he.2
      · exact he.1
    rcases hcoords with h2 | h1
    · simp [Polynomial.coeff_monomial, h2]
    · by_cases h2 : j 2 = d 2 <;> simp [Polynomial.coeff_monomial, h2, h1]
  · simp [n]

private lemma aeval_X' {σ : Type} {S : Type} [CommRing S] [UniformSpace S] [CompleteSpace S]
    [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] [IsUniformAddGroup S]
    [Algebra ℚ S] [ContinuousSMul ℚ S] {a : σ → S} (ha : HasEval a) (i : σ) :
    aeval (R := ℚ) ha (X i) = a i := by
  rw [coe_aeval, eval₂_X]

private lemma continuous_hom_ext {σ S : Type} [CommRing S] [UniformSpace S] [CompleteSpace S]
    [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] [IsUniformAddGroup S]
    [Algebra ℚ S] [ContinuousSMul ℚ S] {g h : MvPowerSeries σ ℚ →ₐ[ℚ] S}
    (hg : Continuous g) (hh : Continuous h) (he : ∀ i, g (X i) = h (X i)) : g = h := by
  rw [← aeval_unique hg, ← aeval_unique hh]
  congr 1
  exact funext he

private lemma continuous_rename' {σ τ : Type} [Finite σ] (f : σ → τ) :
    Continuous (rename (R := ℚ) f) := by
  have h : (rename (R := ℚ) f : MvPowerSeries σ ℚ → MvPowerSeries τ ℚ) =
      subst (X ∘ f) := funext (rename_eq_subst f)
  rw [h]
  exact continuous_subst (HasSubst.X_comp f)

private abbrev R (n : ℕ) := MvPowerSeries (Fin n) ℚ

/- First impose y = xw in the series ring in x, z, and w.
   Then send those three variables to s, sf(t), and t. -/
private def middlePoints : Fin 4 → R 3 := ![X 0, X 0 * X 2, X 1, X 2]

private lemma middle_hasSubst : HasSubst middlePoints := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [middlePoints]

private def middle : R 4 →ₐ[ℚ] R 3 := substAlgHom middle_hasSubst

private def auxPoints (f : B) : Fin 3 → D :=
  ![PowerSeries.X, PowerSeries.X * PowerSeries.C f, PowerSeries.C PowerSeries.X]

private def finalPoints (f : B) : Fin 4 → D :=
  ![PowerSeries.X, PowerSeries.X * PowerSeries.C PowerSeries.X,
    PowerSeries.X * PowerSeries.C f, PowerSeries.C PowerSeries.X]

private lemma nilpotent_C_X : IsTopologicallyNilpotent (PowerSeries.C (PowerSeries.X : B) : D) :=
  IsTopologicallyNilpotent.map PowerSeries.WithPiTopology.continuous_C
    (PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
      PowerSeries.constantCoeff_X)

private lemma aux_hasEval (f : B) : HasEval (auxPoints f) := by
  refine ⟨?_, by simp [Filter.cofinite_eq_bot]⟩
  intro i
  fin_cases i
  · exact PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
      PowerSeries.constantCoeff_X
  · apply PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
    simp [auxPoints]
  · exact nilpotent_C_X

private def finalEval (f : B) : R 4 →ₐ[ℚ] D := (aeval (aux_hasEval f)).comp middle

private lemma middle_X (i : Fin 4) : middle (X i) = middlePoints i :=
  substAlgHom_X middle_hasSubst i

private lemma finalEval_X (f : B) (i : Fin 4) : finalEval f (X i) = finalPoints f i := by
  rw [finalEval, AlgHom.comp_apply, middle_X]
  fin_cases i <;> simp [middlePoints, auxPoints, finalPoints, aeval_X']

private lemma continuous_middle : Continuous (middle : R 4 → R 3) := by
  change Continuous (substAlgHom (R := ℚ) middle_hasSubst : R 4 → R 3)
  rw [coe_substAlgHom]
  exact continuous_subst middle_hasSubst

private lemma continuous_finalEval (f : B) : Continuous (finalEval f : R 4 → D) :=
  (continuous_aeval (aux_hasEval f)).comp continuous_middle

private lemma final_restricts (f : B) :
    (finalEval f).comp (rename (Fin.castSucc : Fin 3 → Fin 4)) =
      aeval (points_hasEval f) := by
  apply continuous_hom_ext
  · exact (continuous_finalEval f).comp (continuous_rename' (Fin.castSucc : Fin 3 → Fin 4))
  · exact continuous_aeval (points_hasEval f)
  intro i
  rw [AlgHom.comp_apply, rename_X, finalEval_X, aeval_X']
  fin_cases i <;> rfl

private def embedB : B →ₐ[ℚ] D where
  toRingHom := PowerSeries.C
  commutes' r := (PowerSeries.algebraMap_apply (R := ℚ) (A := B) (r := r)).symm

private lemma final_on_last (f : B) (g : B) :
    finalEval f (rename (fun _ : Unit => (3 : Fin 4)) g) = PowerSeries.C g := by
  have h : (finalEval f).comp (rename (fun _ : Unit => (3 : Fin 4))) = embedB := by
    apply continuous_hom_ext
    · exact (continuous_finalEval f).comp (continuous_rename' (fun _ : Unit => (3 : Fin 4)))
    · exact PowerSeries.WithPiTopology.continuous_C
    · intro i
      cases i
      rw [AlgHom.comp_apply, rename_X, finalEval_X]
      rfl
  exact DFunLike.congr_fun h g

private lemma X_sub_X_mul_ne_zero {σ : Type} [DecidableEq σ] {i j : σ}
    (hij : i ≠ j) (g : MvPowerSeries σ ℚ) : X i - X j * g ≠ 0 := by
  intro h
  have hn : ¬ Finsupp.single j (1 : ℕ) ≤ Finsupp.single i 1 :=
    fun h => by simpa [Finsupp.single_apply, hij] using h j
  have hc := congrArg (coeff (Finsupp.single i 1)) h
  simp [X_def, coeff_monomial_mul, hn] at hc

private lemma counterexample : ∃ P : Ideal (R 4), P.IsPrime ∧
    ¬ P.height ≤ (P.comap (rename (R := ℚ) (Fin.castSucc : Fin 3 → Fin 4)).toRingHom).height + 1 := by
  obtain ⟨f, hf⟩ := exists_transcendental
  let I := RingHom.ker middle
  let P := RingHom.ker (finalEval f)
  have : IsDomain (R 3) := NoZeroDivisors.to_isDomain _
  have : I.IsPrime := RingHom.ker_isPrime middle
  have : P.IsPrime := RingHom.ker_isPrime (finalEval f)
  -- The relations y - xw and z - xf(w) witness the two strict inclusions.
  have hI : (⊥ : Ideal (R 4)) < I := by
    refine bot_lt_iff_ne_bot.mpr (fun he => ?_)
    have hm : X 1 - X 0 * X 3 ∈ I := by
      change middle (X 1 - X 0 * X 3) = 0
      simp [middle_X, middlePoints]
    rw [he, Ideal.mem_bot] at hm
    exact X_sub_X_mul_ne_zero (show (1 : Fin 4) ≠ 0 by decide) (X 3) hm
  have hIP : I < P := by
    refine lt_of_le_not_ge (fun g hg => ?_) (fun h => ?_)
    · change middle g = 0 at hg
      change finalEval f g = 0
      simp [finalEval, hg]
    · let g : R 4 := rename (fun _ : Unit => (3 : Fin 4)) f
      have hp : X 2 - X 0 * g ∈ P := by
        change finalEval f (X 2 - X 0 * g) = 0
        simp [finalEval_X, finalPoints, g, final_on_last]
      have hq := h hp
      change middle (X 2 - X 0 * g) = 0 at hq
      have hq' : X 1 - X 0 * middle g = 0 := by
        simpa [middle_X, middlePoints] using hq
      exact X_sub_X_mul_ne_zero (show (1 : Fin 3) ≠ 0 by decide) (middle g) hq'
  have hc : P.comap (rename (R := ℚ) (Fin.castSucc : Fin 3 → Fin 4)).toRingHom = ⊥ := by
    change (RingHom.ker (finalEval f)).comap (rename (Fin.castSucc : Fin 3 → Fin 4)) = ⊥
    rw [AlgHom.comap_ker, final_restricts]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (points_injective hf)
  refine ⟨P, inferInstance, ?_⟩
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hI
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime hIP
  rw [Ideal.height_bot, zero_add] at h₁
  rw [hc, Ideal.height_bot, zero_add]
  have h : (1 : ℕ∞) + 1 ≤ P.height := (add_le_add_left h₁ 1).trans h₂
  exact not_le_of_gt (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 1 + 1) h)

end Mo126840

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126840.main) := by
  intro h
  obtain ⟨P, hP, hne⟩ := Mo126840.counterexample
  exact hne (h ℚ 3 P hP)
