import OMAStatements.S_mo_303680

namespace OMA.SurfaceCounterexample

open MvPolynomial
open scoped DirectSum

noncomputable section

private abbrev R := MvPolynomial (Fin 3) ℂ
private abbrev gr := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

private local instance : GradedAlgebra gr := MvPolynomial.gradedAlgebra

private instance (n : ℕ) : Module.Finite ℂ (gr n) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ n)

private lemma weight_three (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = d 0 + d 1 + d 2 := by
  simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

private lemma monomial_mem {I : Ideal R} {i : Fin 3} (hi : X i ∈ I)
    (d : Fin 3 →₀ ℕ) (c : ℂ) (hd : d i ≠ 0) : monomial d c ∈ I := by
  refine I.mem_of_dvd ?_ hi
  have hle : Finsupp.single i 1 ≤ d := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne h]
  refine ⟨monomial (d - Finsupp.single i 1) c, ?_⟩
  rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le hle]

private def P : Ideal R := Ideal.span {X 0, X 1}
private def Q : Ideal R := Ideal.span {X 0}

private lemma X0_mem_P : X (0 : Fin 3) ∈ P := Ideal.subset_span (by simp)

private def axis : R →ₐ[ℂ] Polynomial ℂ :=
  aeval ![0, 0, Polynomial.X]

private lemma axis_coeff (f : R) (n : ℕ) :
    (axis f).coeff n = coeff (Finsupp.single 2 n) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, coeff_add, hp, hq]
  | monomial d c =>
    by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
    · have hd : d = Finsupp.single 2 (d 2) := by
        ext i
        fin_cases i <;> simp_all
      have haxis : axis (monomial d c) = Polynomial.C c * Polynomial.X ^ (d 2) := by
        simp [axis, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, h0, h1]
      rw [haxis, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_monomial]
      have he : (d = Finsupp.single 2 n) ↔ d 2 = n := by
        constructor
        · intro h
          simpa using congrArg (fun e : Fin 3 →₀ ℕ => e 2) h
        · intro h
          exact hd.trans (by rw [h])
      simp [he, eq_comm]
    all_goals
      have hne : d ≠ Finsupp.single 2 n := by
        intro h
        first
        | exact h0 (by rw [h]; simp)
        | exact h1 (by rw [h]; simp)
      simp [axis, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, h0, h1,
        zero_pow, coeff_monomial, hne]

private lemma P_eq_ker : P = RingHom.ker axis.toRingHom := by
  apply le_antisymm
  · rw [P, Ideal.span_le]
    rintro x (rfl | rfl) <;> simp [RingHom.mem_ker, axis]
  · intro f hf
    change axis f = 0 at hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun d hd => ?_
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · have he : d = Finsupp.single 2 (d 2) := by
          ext i
          fin_cases i <;> simp_all
        have h := axis_coeff f (d 2)
        rw [hf, Polynomial.coeff_zero, ← he] at h
        exact ((mem_support_iff.mp hd) h.symm).elim
      · exact monomial_mem (Ideal.subset_span (by simp)) d _ h1
    · exact monomial_mem X0_mem_P d _ h0

private instance : P.IsPrime := by
  rw [P_eq_ker]
  exact RingHom.ker_isPrime axis.toRingHom

private lemma X2_notMem : X (2 : Fin 3) ∉ P := by
  rw [P_eq_ker, RingHom.mem_ker]
  simp [axis]

open OMA.S_mo_303680

private lemma surface : IsPolarizedSurface gr := by
  refine ⟨inferInstance, ?_, ?_, fun p hp => ⟨inferInstance, ?_⟩⟩
  · change MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 0 = _
    rw [MvPolynomial.homogeneousSubmodule_zero]
    exact Submodule.one_eq_span
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp
  · have hnot : ∃ i : Fin 3, X i ∉ p.asIdeal := by
      by_contra! h
      apply hp
      apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
      intro n hn x hx
      rw [x.as_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have he := hx (mem_support_iff.mp hd)
      rw [weight_three] at he
      have hi : ∃ i, d i ≠ 0 := by
        by_contra! hz
        simp [hz] at he
        omega
      obtain ⟨i, hi⟩ := hi
      exact monomial_mem (h i) d _ hi
    obtain ⟨i, hi⟩ := hnot
    exact ⟨0, 1, X i, map_one (C : ℂ →+* R) ▸ isHomogeneous_C (Fin 3) (1 : ℂ),
      isHomogeneous_X (R := ℂ) i, p.isPrime.one_notMem, hi⟩

private lemma nonirrelevant :
    ¬ (HomogeneousIdeal.irrelevant gr).toIdeal ≤ P := by
  intro h
  apply X2_notMem
  have hs := (HomogeneousIdeal.toIdeal_irrelevant_le gr).mp h
  exact hs 1 (by decide) (show X (2 : Fin 3) ∈ gr 1 from isHomogeneous_X ℂ 2)

private lemma P_hom : P.IsHomogeneous gr := by
  apply Ideal.homogeneous_span
  rintro x (rfl | rfl) <;> exact ⟨1, isHomogeneous_X ℂ _⟩

private lemma Q_hom : Q.IsHomogeneous gr := by
  apply Ideal.homogeneous_span
  rintro x rfl
  exact ⟨1, isHomogeneous_X ℂ _⟩

private lemma internal {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : ℕ → Submodule ℂ V) (proj : ∀ i, V →ₗ[ℂ] D i)
    (same : ∀ i (x : D i), proj i x = x)
    (other : ∀ i j (x : D i), i ≠ j → proj j x = 0)
    (total : ∀ x : V, ∃ s : Finset ℕ, (∑ i ∈ s, (proj i x : V)) = x) :
    DirectSum.IsInternal D := by
  classical
  have hc (j : ℕ) :
      (proj j).comp (DirectSum.coeLinearMap D) = DirectSum.component ℂ ℕ (fun i => D i) j := by
    apply DirectSum.linearMap_ext ℂ
    intro i
    ext x : 1
    change proj j (DirectSum.coeLinearMap D (DirectSum.of (fun i => D i) i x)) =
      (DirectSum.of (fun i => D i) i x) j
    rw [DirectSum.coeLinearMap_of]
    by_cases h : i = j
    · subst j
      rw [same, DirectSum.of_eq_same]
    · rw [other i j x h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  change Function.Bijective (DirectSum.coeLinearMap D)
  refine ⟨?_, ?_⟩
  · intro x y h
    apply DFinsupp.ext
    intro j
    exact (LinearMap.congr_fun (hc j) x).symm.trans
      ((congrArg (proj j) h).trans (LinearMap.congr_fun (hc j) y))
  · intro x
    obtain ⟨s, hs⟩ := total x
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => D i) i (proj i x), ?_⟩
    simpa only [map_sum, DirectSum.coeLinearMap_of] using hs

private def piece (I : Ideal R) (n : ℕ) : Submodule ℂ I :=
  (gr n).comap (I.subtype.restrictScalars ℂ)

private lemma proj_eq (x : R) (n : ℕ) :
    (DirectSum.decompose gr x n : R) = homogeneousComponent n x :=
  MvPolynomial.decomposition.decompose'_apply x n

private def part (I : Ideal R) (hI : I.IsHomogeneous gr) (n : ℕ) :
    I →ₗ[ℂ] piece I n := by
  let f : R →ₗ[ℂ] R := homogeneousComponent n
  have hm (x : I) : f (x : R) ∈ I := by
    have := (Ideal.IsHomogeneous.mem_iff gr hI).mp x.2 n
    rw [proj_eq] at this
    exact this
  exact ((f.comp (I.subtype.restrictScalars ℂ)).codRestrict (I.restrictScalars ℂ) hm).codRestrict
    (piece I n) (fun x => homogeneousComponent_mem n x.1)

private lemma part_same (I : Ideal R) (hI : I.IsHomogeneous gr) (n : ℕ) (x : piece I n) :
    part I hI n x = x := by
  apply Subtype.ext
  apply Subtype.ext
  change homogeneousComponent n (x.1 : R) = x.1
  rw [← proj_eq]
  have hx : (x.1 : R) ∈ gr n := x.2
  rw [DirectSum.decompose_of_mem gr hx, DirectSum.of_eq_same]

private lemma part_other (I : Ideal R) (hI : I.IsHomogeneous gr) (i j : ℕ)
    (x : piece I i) (h : i ≠ j) : part I hI j x = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change homogeneousComponent j (x.1 : R) = 0
  rw [← proj_eq]
  have hx : (x.1 : R) ∈ gr i := x.2
  rw [DirectSum.decompose_of_mem gr hx, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  rfl

private lemma part_total (I : Ideal R) (hI : I.IsHomogeneous gr) (x : I)
    (n : ℕ) (hn : (x : R).totalDegree ≤ n) :
    (∑ i ∈ Finset.range (n + 1), (part I hI i x : I)) = x := by
  apply Subtype.ext
  push_cast
  change (∑ i ∈ Finset.range (n + 1), homogeneousComponent i (x : R)) = x.1
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  · exact sum_homogeneousComponent _
  · intro i _ hi
    exact homogeneousComponent_eq_zero i _ (by have := mt Finset.mem_range.mpr hi; omega)

private def idealModule (I : Ideal R) (hI : I.IsHomogeneous gr) :
    GradedTorsionFreeModule gr where
  carrier := I
  scalarTower := inferInstance
  finite := inferInstance
  torsionFree := inferInstance
  piece := piece I
  isInternal := internal _ (part I hI) (part_same I hI) (part_other I hI)
    (fun x => ⟨_, part_total I hI x _ le_rfl⟩)
  smul_mem ha hx := by
    exact IsHomogeneous.mul ha hx

private def E : GradedTorsionFreeModule gr where
  carrier := P × Q
  scalarTower := inferInstance
  finite := inferInstance
  torsionFree := inferInstance
  piece n := (piece P n).prod (piece Q n)
  isInternal := by
    let proj (i : ℕ) : P × Q →ₗ[ℂ] (piece P i).prod (piece Q i) :=
      (((piece P i).subtype.prodMap (piece Q i).subtype).comp
        ((part P P_hom i).prodMap (part Q Q_hom i))).codRestrict ((piece P i).prod (piece Q i))
        (fun x => ⟨(part P P_hom i x.1).2, (part Q Q_hom i x.2).2⟩)
    apply internal _ proj
    · intro i x
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (part_same P P_hom i ⟨x.1.1, x.2.1⟩))
        (congrArg Subtype.val (part_same Q Q_hom i ⟨x.1.2, x.2.2⟩)))
    · intro i j x h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (part_other P P_hom i j ⟨x.1.1, x.2.1⟩ h))
        (congrArg Subtype.val (part_other Q Q_hom i j ⟨x.1.2, x.2.2⟩ h)))
    · rintro ⟨x, y⟩
      let n := max (x : R).totalDegree (y : R).totalDegree
      refine ⟨Finset.range (n + 1), Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sum]
        exact part_total P P_hom x n (le_max_left _ _)
      · rw [Prod.snd_sum]
        exact part_total Q Q_hom y n (le_max_right _ _)
  smul_mem ha hx := ⟨IsHomogeneous.mul ha hx.1, IsHomogeneous.mul ha hx.2⟩

private abbrev F₀ := idealModule P P_hom

private def intoGr (I : Ideal R) (n : ℕ) : piece I n →ₗ[ℂ] gr n :=
  ((I.subtype.restrictScalars ℂ).comp (piece I n).subtype).codRestrict _
    (fun x => x.2)

private lemma intoGr_injective (I : Ideal R) (n : ℕ) :
    Function.Injective (intoGr I n) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : gr n => (z : R)) h))

private instance (I : Ideal R) (n : ℕ) : Module.Finite ℂ (piece I n) :=
  Module.Finite.of_injective _ (intoGr_injective I n)

private lemma rankF₀ : genericRank F₀ = 1 := by
  change Module.finrank R P = 1
  let f : R →ₗ[R] P :=
    (LinearMap.mul R R (X 0)).codRestrict P (fun y => P.mul_mem_right y X0_mem_P)
  have hlo := LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun a b hab => mul_left_cancel₀ (X_ne_zero 0) (congrArg Subtype.val hab))
  have hhi := LinearMap.finrank_le_finrank_of_injective P.subtype_injective
  simp only [Module.finrank_self] at hlo hhi
  omega

private lemma rankE : genericRank E = 2 := by
  change Module.finrank R (P × Q) = 2
  let a : R →ₗ[R] P := (LinearMap.mul R R (X 0)).codRestrict _
    (fun r => P.mul_mem_right r X0_mem_P)
  let b : R →ₗ[R] Q := (LinearMap.mul R R (X 0)).codRestrict _
    (fun r => Q.mul_mem_right r (Ideal.subset_span (by simp)))
  have ha : Function.Injective a := fun x y h =>
    mul_left_cancel₀ (X_ne_zero 0) (congrArg (fun z : P => (z : R)) h)
  have hb : Function.Injective b := fun x y h =>
    mul_left_cancel₀ (X_ne_zero 0) (congrArg (fun z : Q => (z : R)) h)
  have hlo := LinearMap.finrank_le_finrank_of_injective (f := a.prodMap b)
    (fun x y h => Prod.ext (ha (congrArg Prod.fst h)) (hb (congrArg Prod.snd h)))
  have hhi := LinearMap.finrank_le_finrank_of_injective (f := P.subtype.prodMap Q.subtype)
    (fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  have ht : Module.finrank R (R × R) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  omega

private lemma dimE (n : ℕ) :
    Module.finrank ℂ (E.piece n) =
      Module.finrank ℂ (piece P n) + Module.finrank ℂ (piece Q n) := by
  change Module.finrank ℂ ((piece P n).prod (piece Q n)) = _
  let e : ((piece P n).prod (piece Q n)) ≃ₗ[ℂ] (piece P n × piece Q n) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : Module.Free ℂ (piece P n) := Module.Free.of_divisionRing ℂ (piece P n)
  letI : Module.Free ℂ (piece Q n) := Module.Free.of_divisionRing ℂ (piece Q n)
  exact e.finrank_eq.trans Module.finrank_prod

private lemma commonFactor {V : Type} [AddCommGroup V] [Module R V]
    [Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl V)]
    (hV : Module.finrank R V = 1) (f : V →ₗ[R] R) (hf : Function.Injective f)
    (hP : ∀ x, f x ∈ P) : ∃ g : R, Prime g ∧ ∀ x, g ∣ f x := by
  let S := Localization.AtPrime P
  let D := LocalizedModule P.primeCompl V
  let l := LocalizedModule.mkLinearMap P.primeCompl V
  have hr : Module.finrank S D = 1 :=
    (IsLocalization.finrank_eq S P.primeCompl P.primeCompl_le_nonZeroDivisors).trans
      ((IsLocalizedModule.finrank_eq P.primeCompl l P.primeCompl_le_nonZeroDivisors).trans hV)
  let b : Module.Basis Unit S D := Module.basisUnique Unit hr
  obtain ⟨⟨u, s⟩, hs⟩ := IsLocalizedModule.surj P.primeCompl l (b ())
  have hu : u ≠ 0 := by
    intro he
    have hz : (algebraMap R S) (s : R) • b () = (algebraMap R S) (s : R) • (0 : D) := by
      rw [IsScalarTower.algebraMap_smul, ← Submonoid.smul_def s, hs, he, map_zero, smul_zero]
    exact b.ne_zero () ((IsLocalization.map_units S s).smul_left_cancel.mp hz)
  have hfu : f u ≠ 0 := fun h => hu (hf (h.trans (map_zero f).symm))
  obtain ⟨L, hL, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (f u) hfu
  obtain ⟨g, hg, hgP⟩ := (show P.IsPrime from inferInstance).multiset_prod_mem_iff_exists_mem L |>.mp
    ((P.mem_iff_of_associated hassoc).mpr (hP u))
  have hgfu : g ∣ f u := (Multiset.dvd_prod hg).trans hassoc.dvd
  refine ⟨g, hL g hg, fun x => ?_⟩
  let c : S := b.repr (l x) ()
  have hc : l x = c • b () := by
    apply b.repr.injective
    apply Finsupp.ext
    rintro ⟨⟩
    simp [c]
  let a := (IsLocalization.sec P.primeCompl c).1
  let t := (IsLocalization.sec P.primeCompl c).2
  have ht : c * (algebraMap R S) (t : R) = (algebraMap R S) a :=
    IsLocalization.sec_spec P.primeCompl c
  have hh : l (((t : R) * (s : R)) • x) = l (a • u) := by
    have hs' : (algebraMap R S) (s : R) • b () = l u := by
      rw [IsScalarTower.algebraMap_smul, ← Submonoid.smul_def s]
      exact hs
    rw [map_smul, ← IsScalarTower.algebraMap_smul S ((t : R) * (s : R)), map_mul, hc,
      smul_smul, (l.map_smul a u), ← IsScalarTower.algebraMap_smul S a (l u), ← hs', smul_smul]
    congr 1
    calc
      _ = (c * algebraMap R S (t : R)) * algebraMap R S (s : R) := by ac_rfl
      _ = _ := by rw [ht]
  obtain ⟨v, hv⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl l).mp hh
  have he := congrArg f hv
  simp only [Submonoid.smul_def, map_smul, smul_eq_mul] at he
  have hcancel : ((t : R) * (s : R)) * f x = a * f u := by
    apply mul_left_cancel₀ (a := (v : R))
    · exact fun hz => v.2 (hz ▸ P.zero_mem)
    · simpa only [mul_assoc] using he
  have hdvd : g ∣ ((t : R) * (s : R)) * f x := by
    rw [hcancel, mul_comm a]
    exact dvd_mul_of_dvd_left hgfu _
  exact ((hL g hg).dvd_mul.mp hdvd).resolve_left fun h =>
    (show (t : R) * (s : R) ∉ P from (t * s).2) (P.mem_of_dvd h hgP)

private lemma nonzero_injective {V : Type} [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] (hV : Module.finrank R V = 1)
    (f : V →ₗ[R] R) (hf : f ≠ 0) : Function.Injective f := by
  have hR : Module.rank R V = 1 := Module.rank_eq_one_iff_finrank_eq_one.mpr hV
  have hr : 0 < Module.rank R f.range := by
    apply rank_pos_iff_exists_ne_zero.mpr
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (h ⟨f x, x, rfl⟩)
  have hk : Module.rank R f.ker = 0 := by
    have hs := LinearMap.rank_range_add_rank_ker f
    rw [hR] at hs
    by_contra hn
    have hge : (2 : Cardinal) ≤ Module.rank R f.range + Module.rank R f.ker := by
      calc
        (2 : Cardinal) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add (Cardinal.one_le_iff_ne_zero.mpr hr.ne') (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [hs] at hge
    norm_num at hge
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h
  have hpos : 0 < Module.rank R f.ker :=
    rank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun hh => h (congrArg Subtype.val hh)⟩
  rw [hk] at hpos
  exact (lt_irrefl _ hpos)

private lemma topComponent_ne_zero {f : R} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  intro h
  have hn : f.support.Nonempty := by
    by_contra! h
    exact hf (support_eq_empty.mp h)
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup f.support hn (fun d => d.sum fun _ e => e)
  have hw : Finsupp.degree d = f.totalDegree := he.symm
  have hh := congrArg (coeff d) h
  rw [coeff_homogeneousComponent, if_pos hw, coeff_zero] at hh
  exact (mem_support_iff.mp hd) hh

private lemma dim_dvd {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (f : V →ₗ[ℂ] R) (hf : Function.Injective f)
    (hdeg : ∀ x, f x ∈ gr n) (g : R) (hg : g ≠ 0)
    (hdvd : ∀ x, g ∣ f x) : Module.finrank ℂ V ≤ Module.finrank ℂ (gr (n - g.totalDegree)) := by
  let mulG := LinearMap.mul ℂ R g
  let e : R ≃ₗ[ℂ] mulG.range :=
    LinearEquiv.ofInjective mulG (fun _ _ h => mul_left_cancel₀ hg h)
  let f' := f.codRestrict mulG.range (fun x => by
    obtain ⟨z, hz⟩ := hdvd x
    exact ⟨z, hz.symm⟩)
  let q := e.symm.toLinearMap.comp f'
  have hq (x : V) : g * q x = f x := by
    exact congrArg Subtype.val (e.apply_symm_apply (f' x))
  let p := ((homogeneousComponent (n - g.totalDegree)).comp q).codRestrict (gr (n - g.totalDegree))
    (fun x => homogeneousComponent_mem _ _)
  apply LinearMap.finrank_le_finrank_of_injective (f := p)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx₀
  have hf₀ : f x ≠ 0 := fun h => hx₀ (hf (h.trans (map_zero f).symm))
  have hq₀ : q x ≠ 0 := by
    intro h
    apply hf₀
    rw [← hq, h, mul_zero]
  have hdegq : (q x).totalDegree = n - g.totalDegree := by
    have hh := IsHomogeneous.totalDegree (hdeg x) hf₀
    rw [← hq x, totalDegree_mul_of_isDomain hg hq₀] at hh
    omega
  apply topComponent_ne_zero hq₀
  rw [hdegq]
  exact congrArg Subtype.val hx

private lemma dim_mono {a b : ℕ} (h : a ≤ b) :
    Module.finrank ℂ (gr a) ≤ Module.finrank ℂ (gr b) := by
  let f : gr a →ₗ[ℂ] gr b :=
    ((LinearMap.mul ℂ R (X 0 ^ (b - a))).comp (gr a).subtype).codRestrict _ (fun x => by
      change ((X 0 ^ (b - a)) * (x : R)).IsHomogeneous b
      have hh := ((isHomogeneous_X ℂ (0 : Fin 3)).pow (b - a)).mul x.2
      simpa [Nat.sub_add_cancel h] using hh)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy =>
    Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero 0)) (congrArg Subtype.val hxy))

private lemma dimQ_lower {n : ℕ} (hn : 0 < n) :
    Module.finrank ℂ (gr (n - 1)) ≤ Module.finrank ℂ (piece Q n) := by
  let m : gr (n - 1) →ₗ[ℂ] R := (LinearMap.mul ℂ R (X 0)).comp (gr (n - 1)).subtype
  let f := (m.codRestrict (Q.restrictScalars ℂ) fun x =>
    Q.mul_mem_right (x : R) (Ideal.subset_span (by simp))).codRestrict (piece Q n) (fun x => by
      change (X (0 : Fin 3) * (x : R)).IsHomogeneous n
      have hh := (isHomogeneous_X ℂ (0 : Fin 3)).mul x.2
      rwa [show 1 + (n - 1) = n by omega] at hh)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ (X_ne_zero 0)
    (congrArg (fun z : piece Q n => (z.1 : R)) h))

private def binaryIndex (n : ℕ) (i : Fin n) : Fin 3 →₀ ℕ :=
  Finsupp.single 1 (i.val + 1) + Finsupp.single 2 (n - (i.val + 1))

private lemma index_injective (n : ℕ) : Function.Injective (binaryIndex n) := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun d : Fin 3 →₀ ℕ => d 1) h
  simpa [binaryIndex, Finsupp.single_apply] using he

private def binaryMonomial (n : ℕ) (i : Fin n) : piece P n := by
  let d := binaryIndex n i
  have hP : monomial d (1 : ℂ) ∈ P :=
    monomial_mem (Ideal.subset_span (by simp) : X (1 : Fin 3) ∈ P) d 1
      (by simp [d, binaryIndex])
  refine ⟨⟨monomial d 1, hP⟩, isHomogeneous_monomial _ ?_⟩
  have hd : Finsupp.degree d = d 0 + d 1 + d 2 := by
    change (d.sum fun _ e => e) = _
    simp [Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [hd]
  simp [d, binaryIndex, Nat.add_sub_of_le i.isLt]

private lemma dim_gap (n : ℕ) :
    Module.finrank ℂ (piece Q n) + n ≤ Module.finrank ℂ (piece P n) := by
  classical
  let f : piece P n →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    (lcoeff ℂ (binaryIndex n i)).comp ((P.subtype.restrictScalars ℂ).comp (piece P n).subtype)
  have hf : Function.Surjective f := by
    intro x
    refine ⟨Fintype.linearCombination ℂ (binaryMonomial n) x, ?_⟩
    funext j
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
    change (∑ i, f (x i • binaryMonomial n i) j) = x j
    rw [Finset.sum_eq_single j]
    · change coeff (binaryIndex n j) (x j • monomial (binaryIndex n j) (1 : ℂ)) = _
      simp [coeff_smul, coeff_monomial]
    · intro i _ hij
      change coeff (binaryIndex n j) (x i • monomial (binaryIndex n i) (1 : ℂ)) = _
      have hne : binaryIndex n i ≠ binaryIndex n j := fun h => hij (index_injective n h)
      simp [coeff_smul, coeff_monomial, hne]
    · simp
  have hQ : Q ≤ P := Ideal.span_le.mpr (by simpa using X0_mem_P)
  let j : piece Q n →ₗ[ℂ] piece P n :=
    (((Submodule.inclusion hQ).restrictScalars ℂ).comp (piece Q n).subtype).codRestrict _
      (fun x => x.2)
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : piece P n => (z.1 : R)) h))
  have hker (x : piece Q n) : j x ∈ f.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change coeff (binaryIndex n i) (x.1 : R) = 0
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp x.1.2
    rw [hy, mul_comm, coeff_mul_X', if_neg]
    simp [Finsupp.mem_support_iff, binaryIndex]
  letI : Module.Finite ℂ f.ker :=
    Module.Finite.of_injective ((intoGr P n).comp f.ker.subtype)
      ((intoGr_injective P n).comp f.ker.subtype_injective)
  have h₁ := LinearMap.finrank_le_finrank_of_injective (f := j.codRestrict f.ker hker)
    (fun _ _ h => hj (congrArg Subtype.val h))
  have h₂ : Module.finrank ℂ f.range = n := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have h₃ := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := ↥(piece P n)) (V₂ := Fin n → ℂ) f
  omega

private lemma degree_pos {g : R} (hg : Prime g) : 0 < g.totalDegree := by
  by_contra! h
  have he : g.totalDegree = 0 := by omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp he
  have hne : coeff 0 g ≠ 0 := by
    intro hz
    exact hg.ne_zero (by simpa only [hz, map_zero] using hc)
  exact hg.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hne, he⟩)

private lemma good (F : GradedTorsionFreeModule gr)
    (hF : IsLowerRankSubsheaf F E) (hv : IsVectorBundle F) : slopeLess F E := by
  obtain ⟨hpos, hlt, i, hi, hgi⟩ := hF
  have hr : genericRank F = 1 := by rw [rankE] at hlt; omega
  letI : Module.IsTorsionFree R F.carrier := F.torsionFree
  letI : IsScalarTower ℂ R F.carrier := F.scalarTower
  let a : F.carrier →ₗ[R] R := P.subtype.comp ((LinearMap.fst R P Q).comp i)
  let b : F.carrier →ₗ[R] R := Q.subtype.comp ((LinearMap.snd R P Q).comp i)
  have project (f : F.carrier →ₗ[R] R) (hf : Function.Injective f)
      (hd : ∀ n (x : F.piece n), f x.1 ∈ gr n)
      (g : R) (hg : g ≠ 0) (hgdeg : 0 < g.totalDegree) (hdvd : ∀ x, g ∣ f x)
      (n : ℕ) (hn : 0 < n) :
      Module.finrank ℂ (F.piece n) ≤ Module.finrank ℂ (piece Q n) := by
    let j := (f.restrictScalars ℂ).comp (F.piece n).subtype
    exact (dim_dvd j (hf.comp (F.piece n).subtype_injective) (hd n) g hg
      (fun x => hdvd x.1)).trans
        ((dim_mono (show n - g.totalDegree ≤ n - 1 by omega)).trans (dimQ_lower hn))
  have bound (n : ℕ) (hn : 0 < n) :
      Module.finrank ℂ (F.piece n) ≤ Module.finrank ℂ (piece Q n) := by
    by_cases hb : b = 0
    · have ha : Function.Injective a := by
        intro x y he
        apply hi
        apply Prod.ext
        · exact Subtype.ext he
        · exact Subtype.ext (by
            change b x = b y
            rw [hb]
            rfl)
      letI : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl F.carrier) :=
        hv ⟨P, inferInstance⟩ nonirrelevant
      obtain ⟨g, hg, hdvd⟩ := commonFactor hr a ha (fun x => (i x).1.2)
      exact project a ha (fun k x => (show i x.1 ∈ (piece P k).prod (piece Q k)
        from hgi k x.1 x.2).1) g hg.ne_zero (degree_pos hg) hdvd n hn
    · exact project b (nonzero_injective hr b hb) (fun k x =>
        (show i x.1 ∈ (piece P k).prod (piece Q k) from hgi k x.1 x.2).2)
        (X 0) (X_ne_zero 0) (by rw [totalDegree_X]; decide)
        (fun x => Ideal.mem_span_singleton.mp (i x).2.2) n hn
  refine ⟨1 / 2, by norm_num, 1, fun n hn => ?_⟩
  have hb : (Module.finrank ℂ (F.piece n) : ℚ) ≤ Module.finrank ℂ (piece Q n) := by
    exact_mod_cast bound n (by omega)
  have hg : (Module.finrank ℂ (piece Q n) : ℚ) + n ≤ Module.finrank ℂ (piece P n) := by
    exact_mod_cast dim_gap n
  norm_num [normalizedHilbertFunction, rankE, hr, dimE]
  linarith

private lemma bad : ¬ IsSlopeStable E := by
  intro h
  have hsub : IsLowerRankSubsheaf F₀ E := by
    refine ⟨by rw [rankF₀]; decide, by rw [rankF₀, rankE]; decide,
      (LinearMap.id : P →ₗ[R] P).prod (0 : P →ₗ[R] Q), ?_, ?_⟩
    · exact fun _ _ he => congrArg Prod.fst he
    · exact fun n x hx => ⟨hx, (piece Q n).zero_mem⟩
  obtain ⟨ε, hε, N, hN⟩ := h F₀ hsub
  let n := max N 1
  have hh := hN n (le_max_left N 1)
  have hg : (Module.finrank ℂ (piece Q n) : ℚ) ≤ Module.finrank ℂ (piece P n) := by
    exact_mod_cast (show Module.finrank ℂ (piece Q n) ≤ Module.finrank ℂ (piece P n) by
      have := dim_gap n
      omega)
  have hn : (0 : ℚ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hεn := mul_pos hε hn
  norm_num [normalizedHilbertFunction, rankE, rankF₀, dimE] at hh
  change ε * (n : ℚ) ≤
    ((Module.finrank ℂ (piece P n) : ℚ) + Module.finrank ℂ (piece Q n)) / 2 -
      Module.finrank ℂ (piece P n) at hh
  linarith

end

end OMA.SurfaceCounterexample

open OMA.SurfaceCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303680.main) := by
  intro h
  letI : GradedAlgebra gr := MvPolynomial.gradedAlgebra
  exact bad ((h gr surface E (by rw [rankE]; decide)).mpr good)
