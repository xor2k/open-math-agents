import OMAStatements.S_mo_178185

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Filter Polynomial Topology

noncomputable section

universe u

namespace OMA.Mo178185

/-!
Glue the spectrum of the product of copies of a field K to the spectrum of sequences in K
whose tails are constant in an algebraically closed subfield k. The common open is the
disjoint union of the coordinate spectra. A proper finite extension L of K gives a finite
cover of the product chart, with a copy of Spec L above every coordinate.
-/

private def tailRing {k K : Type*} [Field k] [Field K] (a : k →+* K) :
    Subring (ℕ → K) where
  carrier := {x | ∃ c : k, ∀ᶠ n in atTop, x n = a c}
  zero_mem' := ⟨0, Filter.Eventually.of_forall (by simp)⟩
  one_mem' := ⟨1, Filter.Eventually.of_forall (by simp)⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, (hc.and hd).mono fun n ⟨hn, hm⟩ => by simp [hn, hm]⟩
  mul_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, (hc.and hd).mono fun n ⟨hn, hm⟩ => by simp [hn, hm]⟩
  neg_mem' := by
    rintro x ⟨c, hc⟩
    exact ⟨-c, hc.mono fun n hn => by simp [hn]⟩

private def supported {k K : Type*} [Field k] [Field K] (a : k →+* K)
    (n : ℕ) (v : K) : tailRing a :=
  ⟨Function.update 0 n v, 0, eventually_atTop.2
    ⟨n + 1, fun m hm => by
      have h : m ≠ n := by omega
      simp [Function.update_of_ne h]⟩⟩

private def evalTail {k K : Type*} [Field k] [Field K] (a : k →+* K) (n : ℕ) :
    tailRing a →+* K :=
  (Pi.evalRingHom (fun _ : ℕ => K) n).comp (tailRing a).subtype

private lemma evalTail_open {k K : Type*} [Field k] [Field K]
    (a : k →+* K) (n : ℕ) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (evalTail a n))) := by
  let := (evalTail a n).toAlgebra
  have : IsLocalization.Away (supported a n 1) K := by
    apply IsLocalization.away_of_isIdempotentElem_of_mul
    · apply Subtype.ext
      funext m
      by_cases h : m = n <;> simp [supported, Function.update_of_ne, h]
    · intro x y
      change x.val n = y.val n ↔ _
      constructor
      · intro h
        apply Subtype.ext
        funext m
        by_cases hm : m = n <;> simp [supported, Function.update_of_ne, hm, h]
      · intro h
        simpa [supported] using congrArg (fun z : tailRing a => z.val n) h
    · exact fun v => ⟨supported a n v, by simp [RingHom.algebraMap_toAlgebra, evalTail, supported]⟩
  exact IsOpenImmersion.of_isLocalization (supported a n 1)

private abbrev copies (K : Type u) [Field K] : ℕ → Scheme.{u} :=
  fun _ => Spec (CommRingCat.of K)

private lemma coordinate_opens {K R : Type u} [Field K] [CommRing R]
    (f : ℕ → R →+* K) [∀ n, IsOpenImmersion (Spec.map (CommRingCat.ofHom (f n)))]
    (hsep : ∀ i j, i ≠ j → ∃ r, f i r = 0 ∧ f j r = 1) :
    IsOpenImmersion (Sigma.desc (f := copies K)
      (fun n => Spec.map (CommRingCat.ofHom (f n)))) := by
  apply isOpenImmersion_sigmaDesc
  intro i j hij
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  obtain ⟨r, hi, hj⟩ := hsep i j hij
  have hr : r ∈ (PrimeSpectrum.comap (f i) x).asIdeal := by
    change f i r ∈ x.asIdeal
    rw [hi]
    exact x.asIdeal.zero_mem
  change PrimeSpectrum.comap (f i) x = PrimeSpectrum.comap (f j) y at h
  rw [h] at hr
  change f j r ∈ y.asIdeal at hr
  rw [hj] at hr
  exact y.2.ne_top ((Ideal.eq_top_iff_one _).mpr hr)

private def tailChart {k K : Type u} [Field k] [Field K] (a : k →+* K) :
    (∐ copies K) ⟶ Spec (CommRingCat.of (tailRing a)) :=
  Sigma.desc fun n => Spec.map (CommRingCat.ofHom (evalTail a n))

private instance tailChart_open {k K : Type u} [Field k] [Field K] (a : k →+* K) :
    IsOpenImmersion (tailChart a) := by
  let (n : ℕ) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (evalTail a n))) :=
    evalTail_open a n
  apply coordinate_opens (evalTail a)
  intro i j hij
  refine ⟨supported a j 1, ?_, ?_⟩
  · change Function.update (0 : ℕ → K) j 1 i = 0
    simp [hij]
  · change Function.update (0 : ℕ → K) j 1 j = 1
    simp

private def productChart (K : Type u) [Field K] :
    (∐ copies K) ⟶ Spec (CommRingCat.of (ℕ → K)) :=
  Sigma.desc fun n => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ => K) n))

private instance productChart_open (K : Type u) [Field K] : IsOpenImmersion (productChart K) := by
  apply coordinate_opens (Pi.evalRingHom (fun _ : ℕ => K))
  intro i j hij
  exact ⟨Function.update (0 : ℕ → K) j 1, by simp [hij], by simp⟩

private lemma tailChart_dense {k K : Type u} [Field k] [Field K] (a : k →+* K) :
    Dense (Set.range (tailChart a)) := by
  change Dense (Set.range (tailChart a) : Set (PrimeSpectrum (tailRing a)))
  apply PrimeSpectrum.isBasis_basic_opens.dense_iff.mpr
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ ⟨p, hp⟩
  have hr : r ≠ 0 := fun h => hp (h ▸ p.asIdeal.zero_mem)
  obtain ⟨n, hn⟩ : ∃ n, r.val n ≠ 0 := by
    by_contra! h
    exact hr (Subtype.ext (funext h))
  let x : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨PrimeSpectrum.comap (evalTail a n) x, ?_, ?_⟩
  · exact fun h => hn (Ideal.mem_bot.mp h)
  · refine ⟨Sigma.ι (copies K) n x, ?_⟩
    exact congrArg (fun f : copies K n ⟶ Spec (CommRingCat.of (tailRing a)) => f x)
      (Sigma.ι_desc _ _)

private inductive Chart : Type u
  | left
  | right

section Gluing

variable {W A B : Scheme.{u}} (a : W ⟶ A) (b : W ⟶ B)
  [IsOpenImmersion a] [IsOpenImmersion b]

private abbrev chartObj : Chart → Scheme
  | Chart.left => A
  | Chart.right => B

private abbrev overlapObj : Chart × Chart → Scheme
  | (Chart.left, Chart.left) => A
  | (Chart.right, Chart.right) => B
  | _ => W

private abbrev overlapMap : ∀ i j, overlapObj (W := W) (A := A) (B := B) (i, j) ⟶
    chartObj (A := A) (B := B) i
  | Chart.left, Chart.left => 𝟙 A
  | Chart.left, Chart.right => a
  | Chart.right, Chart.left => b
  | Chart.right, Chart.right => 𝟙 B

private instance overlapMap_open (i j) : IsOpenImmersion (overlapMap a b i j) := by
  cases i <;> cases j <;> dsimp [overlapMap] <;> infer_instance

private def transition : ∀ i j, overlapObj (W := W) (A := A) (B := B) (i, j) ⟶
    overlapObj (W := W) (A := A) (B := B) (j, i)
  | Chart.left, Chart.left => 𝟙 A
  | Chart.left, Chart.right => 𝟙 W
  | Chart.right, Chart.left => 𝟙 W
  | Chart.right, Chart.right => 𝟙 B

private def tripleMap : ∀ i j k, pullback (overlapMap a b i j) (overlapMap a b i k) ⟶
    pullback (overlapMap a b j k) (overlapMap a b j i)
  | Chart.left, Chart.left, Chart.left => 𝟙 _
  | Chart.left, Chart.left, Chart.right => (pullbackSymmetry _ _).hom
  | Chart.left, Chart.right, Chart.left => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | Chart.left, Chart.right, Chart.right => pullback.lift (pullback.fst _ _ ≫ b) (pullback.fst _ _) (by simp)
  | Chart.right, Chart.left, Chart.left => pullback.lift (pullback.fst _ _ ≫ a) (pullback.fst _ _) (by simp)
  | Chart.right, Chart.left, Chart.right => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | Chart.right, Chart.right, Chart.left => (pullbackSymmetry _ _).hom
  | Chart.right, Chart.right, Chart.right => 𝟙 _

private abbrev glueTwo : Scheme.GlueData where
  J := Chart
  U := chartObj
  V := overlapObj
  f := overlapMap a b
  f_id i := by cases i <;> dsimp [overlapMap] <;> infer_instance
  t := transition
  t_id i := by cases i <;> rfl
  t' := tripleMap a b
  t_fac i j k := by
    cases i <;> cases j <;> cases k <;>
      dsimp only [tripleMap, transition, overlapMap] <;>
      simp only [Category.id_comp, Category.comp_id, pullbackSymmetry_hom_comp_snd]
    all_goals first
      | exact pullback.lift_snd _ _ _
      | exact (fst_eq_snd_of_mono_eq _).symm
  cocycle i j k := by
    cases i <;> cases j <;> cases k <;>
      dsimp only [tripleMap, overlapMap] <;>
      apply pullback.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        pullbackSymmetry_hom_comp_fst_assoc]
    all_goals first
      | exact fst_eq_snd_of_mono_eq _
      | exact (fst_eq_snd_of_mono_eq _).symm
      | simpa using pullback.condition (f := a) (g := 𝟙 A)
      | simpa using (pullback.condition (f := 𝟙 A) (g := a)).symm
      | simpa using pullback.condition (f := b) (g := 𝟙 B)
      | simpa using (pullback.condition (f := 𝟙 B) (g := b)).symm
  f_open := overlapMap_open a b

private lemma glueTwo_condition :
    a ≫ (glueTwo a b).ι Chart.left = b ≫ (glueTwo a b).ι Chart.right := by
  simpa [glueTwo, transition, overlapMap] using ((glueTwo a b).glue_condition Chart.left Chart.right).symm

end Gluing

section Algebra

variable {k K L : Type u} [Field k] [Field K] [Field L]
  (a : k →+* K) (b : K →+* L)

private def tailValue (x : tailRing a) : k := x.property.choose

private lemma eventually_tailValue (x : tailRing a) :
    ∀ᶠ n in atTop, evalTail a n x = a (tailValue a x) :=
  x.property.choose_spec

private lemma tailValue_unique (x : tailRing a) (c : k)
    (h : ∀ᶠ n in atTop, evalTail a n x = a c) :
    tailValue a x = c := by
  obtain ⟨n, hn, hn'⟩ := ((eventually_tailValue a x).and h).exists
  exact a.injective (hn.symm.trans hn')

private def tailLimit : tailRing a →+* k where
  toFun := tailValue a
  map_zero' := tailValue_unique a _ _ (by simp)
  map_one' := tailValue_unique a _ _ (by simp)
  map_add' x y := tailValue_unique a _ _
    (((eventually_tailValue a x).and (eventually_tailValue a y)).mono
      fun n ⟨hx, hy⟩ => by simp [hx, hy])
  map_mul' x y := tailValue_unique a _ _
    (((eventually_tailValue a x).and (eventually_tailValue a y)).mono
      fun n ⟨hx, hy⟩ => by simp [hx, hy])

private lemma eventually_polynomial (p : (tailRing a)[X]) :
    ∀ᶠ n in atTop, p.map (b.comp (evalTail a n)) = (p.map (tailLimit a)).map (b.comp a) := by
  have h := (eventually_all_finset p.support).2 fun i _ => eventually_tailValue a (p.coeff i)
  filter_upwards [h] with n hn
  ext i
  by_cases hi : i ∈ p.support
  · simp only [coeff_map, RingHom.comp_apply]
    exact congrArg b (hn i hi)
  · simp [notMem_support_iff.mp hi]

private lemma integral_in_range [IsAlgClosed k] {z : L}
    (h : (b.comp a).IsIntegralElem z) : z ∈ (b.comp a).range := by
  let : Algebra k L := (b.comp a).toAlgebra
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k L)).surjective ⟨z, h⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- Each generator satisfies a monic equation whose coefficients eventually lie in k.
At a single sufficiently late coordinate, every generator therefore has image in k,
and the entire algebra has image in K. -/
private lemma finite_tail_obstruction [IsAlgClosed k] {T : Type u} [CommRing T]
    (q : tailRing a →+* T) (hq : q.Finite) (φ : ℕ → T →+* L)
    (hφ : ∀ n, (φ n).comp q = b.comp (evalTail a n)) :
    ∃ n, (φ n).range ≤ b.range := by
  classical
  let : Algebra (tailRing a) T := q.toAlgebra
  have : Module.Finite (tailRing a) T := hq
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := tailRing a) (M := T)
  have he (x : T) : ∀ᶠ n in atTop, φ n x ∈ b.range := by
    obtain ⟨p, hp, hx⟩ := hq.to_isIntegral x
    filter_upwards [eventually_polynomial a b p] with n hn
    have hroot : p.eval₂ (b.comp (evalTail a n)) (φ n x) = 0 := by
      rw [← hφ n, ← Polynomial.hom_eval₂, hx, map_zero]
    have hroot' : (p.map (tailLimit a)).eval₂ (b.comp a) (φ n x) = 0 := by
      rw [← Polynomial.eval_map, ← hn, Polynomial.eval_map]
      exact hroot
    obtain ⟨c, hc⟩ := integral_in_range a b ⟨_, hp.map _, hroot'⟩
    exact ⟨a c, hc⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finset s).2 fun x _ => he x).exists
  refine ⟨n, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span (tailRing a) (s : Set T) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact hn x hx
  | zero => simpa only [map_zero] using b.range.zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using b.range.add_mem hx hy
  | smul r x _ hx =>
    have hr : φ n (q r) ∈ b.range :=
      ⟨evalTail a n r, DFunLike.congr_fun (hφ n).symm r⟩
    change φ n (q r * x) ∈ b.range
    rw [map_mul]
    exact b.range.mul_mem hr hx

end Algebra

private abbrev baseField := AlgebraicClosure (ULift.{u} ℚ)
private abbrev functionField := RatFunc baseField
private abbrev quadratic : functionField[X] := X ^ 2 - C RatFunc.X
private abbrev quadraticField := AdjoinRoot quadratic

private lemma square_ne_X (r : functionField) : r ^ 2 ≠ RatFunc.X := by
  intro h
  have hr : r ≠ 0 := by
    intro hz
    exact RatFunc.X_ne_zero (by simpa [hz] using h.symm)
  have hdeg := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hr hr, RatFunc.intDegree_X] at hdeg
  omega

private instance : Fact (Irreducible quadratic) :=
  ⟨(X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).2 square_ne_X⟩

private instance : Module.Finite functionField quadraticField :=
  (monic_X_pow_sub_C RatFunc.X (by decide : 2 ≠ 0)).finite_adjoinRoot

private lemma quadratic_not_surjective :
    ¬ Function.Surjective (algebraMap functionField quadraticField) := by
  intro h
  obtain ⟨r, hr⟩ := h (AdjoinRoot.root quadratic)
  have hroot := AdjoinRoot.eval₂_root quadratic
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
    ← AdjoinRoot.algebraMap_eq, ← hr, ← map_pow] at hroot
  exact square_ne_X r ((algebraMap functionField quadraticField).injective hroot)

private lemma product_finite (K L : Type u) [Field K] [Field L] [Algebra K L] [Module.Finite K L] :
    RingHom.Finite (algebraMap (ℕ → K) (ℕ → L)) := by
  classical
  apply RingHom.finite_algebraMap.mpr
  let e := Module.Free.chooseBasis K L
  let : Fintype (Module.Free.ChooseBasisIndex K L) := Fintype.ofFinite _
  refine ⟨⟨Finset.univ.image (fun i => (fun _ : ℕ => e i)), ?_⟩⟩
  refine top_unique fun x _ => ?_
  have hsum : (∑ i, (fun n => e.repr (x n) i) • (fun _ : ℕ => e i)) = x := by
    funext n
    simp [Finset.sum_apply, e.sum_repr]
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- A monomorphism from Spec L that factors through Spec K forces K → L to be an epimorphism,
and a finite epimorphism of rings is surjective. -/
private lemma surjective_of_mono_factor {T K L : Type u} [CommRing T] [Field K] [Field L]
    (b : K →+* L) (hb : b.Finite) (φ : T →+* L)
    (hφ : φ.range ≤ b.range)
    [Mono (Spec.map (CommRingCat.ofHom φ))] : Function.Surjective b := by
  let e : K ≃+* b.range := RingEquiv.ofBijective b.rangeRestrict
    ⟨fun _ _ h => b.injective (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  let ψ : T →+* K := e.symm.toRingHom.comp (φ.codRestrict b.range fun x => hφ ⟨x, rfl⟩)
  have he : b.comp ψ = φ := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (φ.codRestrict b.range
      (fun z => hφ ⟨z, rfl⟩) x))
  have : Epi (CommRingCat.ofHom b) := by
    constructor
    intro R f g h
    apply Spec.map_injective
    apply (cancel_mono (Spec.map (CommRingCat.ofHom φ))).mp
    have hc : CommRingCat.ofHom φ = CommRingCat.ofHom ψ ≫ CommRingCat.ofHom b :=
      congrArg CommRingCat.ofHom he.symm
    simp only [hc, Spec.map_comp, ← Category.assoc]
    rw [← Spec.map_comp (CommRingCat.ofHom b) f, ← Spec.map_comp (CommRingCat.ofHom b) g, h]
  exact RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom b) hb

private lemma chart_dense {W A B : Scheme.{u}} (a : W ⟶ A) (b : W ⟶ B)
    [IsOpenImmersion a] [IsOpenImmersion b] (hb : Dense (Set.range b)) :
    Dense (Set.range ((glueTwo a b).ι Chart.left)) := by
  intro x
  rcases (glueTwo a b).ι_jointly_surjective x with ⟨i, y, rfl⟩
  cases i
  · exact subset_closure ⟨y, rfl⟩
  · let j : B ⟶ (glueTwo a b).glued := (glueTwo a b).ι Chart.right
    have h : Set.range (b ≫ j) ⊆ Set.range ((glueTwo a b).ι Chart.left) := by
      rw [← glueTwo_condition a b]
      rintro _ ⟨z, rfl⟩
      exact ⟨a z, rfl⟩
    apply closure_mono h
    have hy : j y ∈ j '' closure (Set.range b) := ⟨y, hb y, rfl⟩
    change j y ∈ closure (Set.range (j ∘ b))
    rw [Set.range_comp]
    exact image_closure_subset_closure_image j.continuous hy

private lemma no_extension {k K L : Type u} [Field k] [Field K] [Field L] [IsAlgClosed k]
    (a : k →+* K) [Algebra K L] [Module.Finite K L]
    (hb : ¬ Function.Surjective (algebraMap K L))
    (hmain : type_of% @OMA.S_mo_178185.main.{u}) : False := by
  let b := algebraMap K L
  let A := Spec (CommRingCat.of (ℕ → K))
  let B := Spec (CommRingCat.of (tailRing a))
  let X := Spec (CommRingCat.of (ℕ → L))
  let p : X ⟶ A := Spec.map (CommRingCat.ofHom (algebraMap (ℕ → K) (ℕ → L)))
  have hp := product_finite K L
  have : IsFinite p := (IsFinite.SpecMap_iff _).2 hp
  have : Surjective p := ⟨hp.to_isIntegral.comap_surjective (fun x y h => funext fun n =>
    b.injective (congr_fun h n))⟩
  let c : (∐ copies K) ⟶ A := productChart K
  have : IsOpenImmersion c := productChart_open K
  let d : (∐ copies K) ⟶ B := tailChart a
  let D := glueTwo c d
  let i : A ⟶ D.glued := (glueTwo c d).ι Chart.left
  let j : B ⟶ D.glued := (glueTwo c d).ι Chart.right
  have : IsOpenImmersion i := Scheme.GlueData.ι_isOpenImmersion D Chart.left
  have : IsOpenImmersion j := Scheme.GlueData.ι_isOpenImmersion D Chart.right
  let U := i.opensRange
  let eU : A ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq i U.ι U.range_ι.symm
  have hU : eU.hom ≫ U.ι = i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hcompact : IsCompact (U : Set D.glued) := isCompact_range i.continuous
  have hdense : Dense (U : Set D.glued) := chart_dense c d (tailChart_dense a)
  obtain ⟨Y, g, hg, e, he⟩ := hmain D.glued U hcompact hdense X (p ≫ eU.hom)
    inferInstance inferInstance
  let Z := pullback g j
  let s : Z ⟶ B := pullback.snd g j
  have : IsAffine Z := isAffine_of_isAffineHom s
  let T := Γ(Z, ⊤)
  let E : Z ≅ Spec T := Z.isoSpec
  let q : CommRingCat.of (tailRing a) ⟶ T := Spec.preimage (E.inv ≫ s)
  have hq : q.hom.Finite := by
    apply (IsFinite.SpecMap_iff q).mp
    rw [Spec.map_preimage]
    infer_instance
  let v : ℕ → (Spec (CommRingCat.of L) ⟶ X) :=
    fun n => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ => L) n))
  let w : ℕ → (Spec (CommRingCat.of K) ⟶ B) :=
    fun n => Spec.map (CommRingCat.ofHom (evalTail a n))
  let β : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom b)
  let u (n : ℕ) : Spec (CommRingCat.of L) ⟶ Y :=
    v n ≫ e.inv ≫ pullback.fst g U.ι
  have hc (n : ℕ) : u n ≫ g = (β ≫ w n) ≫ j := by
    have he' : e.inv ≫ pullback.snd g U.ι = p ≫ eU.hom := by rw [← he]; simp
    have hv : v n ≫ p = β ≫ Sigma.ι (copies K) n ≫ c := by
      simp only [c, productChart, Sigma.ι_desc, v, p, β, ← Spec.map_comp]
      rfl
    have hw : w n = Sigma.ι (copies K) n ≫ d := (Sigma.ι_desc _ _).symm
    simp only [u, Category.assoc, pullback.condition, ← Category.assoc (e.inv),
      he', Category.assoc, hU]
    rw [← Category.assoc (v n), hv, hw]
    simp only [Category.assoc]
    rw [glueTwo_condition c d]
  let ℓ (n : ℕ) : Spec (CommRingCat.of L) ⟶ Z := pullback.lift (u n) (β ≫ w n) (hc n)
  have hopen (n : ℕ) : IsOpenImmersion (ℓ n) := by
    have : IsOpenImmersion (ℓ n ≫ pullback.fst g j) := by
      rw [show ℓ n ≫ pullback.fst g j = u n from pullback.lift_fst _ _ _]
      dsimp only [u, v]
      infer_instance
    exact IsOpenImmersion.of_comp (ℓ n) (pullback.fst g j)
  let φ (n : ℕ) : T ⟶ CommRingCat.of L := Spec.preimage (ℓ n ≫ E.hom)
  have hf (n : ℕ) : (φ n).hom.comp q.hom = b.comp (evalTail a n) := by
    have hh : q ≫ φ n = CommRingCat.ofHom (evalTail a n) ≫ CommRingCat.ofHom b := by
      apply Spec.map_injective
      simp only [Spec.map_comp, q, φ, Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
      exact pullback.lift_snd (u n) (β ≫ w n) (hc n)
    exact congrArg CommRingCat.Hom.hom hh
  obtain ⟨n, hn⟩ := finite_tail_obstruction a b q.hom hq (fun n => (φ n).hom) hf
  have : Mono (Spec.map (CommRingCat.ofHom (φ n).hom)) := by
    change Mono (Spec.map (Spec.preimage (ℓ n ≫ E.hom)))
    rw [Spec.map_preimage]
    infer_instance
  exact hb (surjective_of_mono_factor b (RingHom.finite_algebraMap.mpr inferInstance) _ hn)

end OMA.Mo178185

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178185.main) := by
  intro h
  exact Mo178185.no_extension (algebraMap Mo178185.baseField Mo178185.functionField)
    Mo178185.quadratic_not_surjective h
