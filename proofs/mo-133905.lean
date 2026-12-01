import OMAStatements.S_mo_133905

namespace OMA.S_mo_133905

open Module Matrix
open scoped QuadraticAlgebra

private abbrev Reduction (p : ℕ) (A : Type*) [CommRing A] :=
  A ⧸ Ideal.span {(p : A)}

private lemma p_pow_eq_zero (p n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod (p ^ n)) A] : (p : A) ^ n = 0 := by
  have h : (p : ZMod (p ^ n)) ^ n = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa using congrArg (algebraMap (ZMod (p ^ n)) A) h

private lemma nilpotent_reduction_ideal (p n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod (p ^ n)) A] : IsNilpotent (Ideal.span {(p : A)}) := by
  refine ⟨n, ?_⟩
  rw [Ideal.span_singleton_pow, p_pow_eq_zero p n A, Ideal.span_singleton_zero, Ideal.zero_eq_bot]

private def reduceBase (p n : ℕ) (hn : 1 ≤ n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)

private lemma reduceBase_ker (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    RingHom.ker (reduceBase p n hn) = Ideal.span {(p : ZMod (p ^ n))} := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ext x
  rw [RingHom.mem_ker, ← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y : ZMod (p ^ n)), by rw [← Nat.cast_mul, ← hy]⟩
  · rintro ⟨y, hy⟩
    have h := congrArg (reduceBase p n hn) hy
    simpa only [map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      ZMod.natCast_eq_zero_iff] using h

private lemma base_local (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    IsLocalRing (ZMod (p ^ n)) := by
  let e := (reduceBase p n hn).quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (reduceBase p n hn))
  let : IsLocalHom (reduceBase p n hn) := ⟨fun x hx => by
    apply (nilpotent_reduction_ideal p n (ZMod (p ^ n))).isUnit_quotient_mk_iff.mp
    rw [← reduceBase_ker p n hn]
    simpa [e] using hx.map e.symm⟩
  exact (reduceBase p n hn).domain_isLocalRing

section Quadratic

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

-- adapted from `QuadraticAlgebra.leftMulMatrix_eq` in Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H2.R1.H1.lean.
private lemma quadratic_leftMulMatrix {a b : R} (x : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (QuadraticAlgebra.basis a b) x =
      !![x.re, a * x.im; x.im, x.re + b * x.im] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    simp [QuadraticAlgebra.basis]

-- adapted from `QuadraticAlgebra.discr_basis_int` in Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H2.R1.H1.lean.
private lemma quadratic_discr (a b : R) :
    Algebra.discr R (QuadraticAlgebra.basis a b) = 4 * a + b ^ 2 := by
  -- adapted from `QuadraticAlgebra.trace_int` in Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H2.R1.H1.lean.
  have trace (x : QuadraticAlgebra R a b) :
      Algebra.trace R (QuadraticAlgebra R a b) x = 2 * x.re + b * x.im := by
    rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), quadratic_leftMulMatrix]
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  -- adapted from `QuadraticAlgebra.traceMatrix_basis_int` in Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H2.R1.H1.lean.
  have hmat : Algebra.traceMatrix R (QuadraticAlgebra.basis a b) =
      !![2, b; b, 2 * a + b ^ 2] := by
    ext i j
    simp only [Algebra.traceMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [trace, QuadraticAlgebra.basis, pow_two]
  rw [Algebra.discr_def, hmat]
  simp [Matrix.det_fin_two]
  ring

private lemma unit_discr_of_basis (c d : Basis (Fin 2) R A)
    (h : IsUnit (Algebra.discr R c)) : IsUnit (Algebra.discr R d) := by
  rw [← d.toMatrix_map_vecMul c, Algebra.discr_of_matrix_vecMul] at h
  exact isUnit_of_mul_isUnit_right h

-- Multiplying the expansion of 1 by a basis vector shows its coordinates generate the unit ideal.
private lemma unit_coordinate_of_one [IsLocalRing R] (c : Basis (Fin 2) R A) :
    IsUnit (c.repr 1 0) ∨ IsUnit (c.repr 1 1) := by
  have h := c.sum_repr (1 : A)
  rw [Fin.sum_univ_two] at h
  have h' := congrArg (fun x : A => c.repr (x * c 0) 0) h
  simp only [add_mul, Algebra.smul_mul_assoc, map_add, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, one_mul, Basis.repr_self,
    Finsupp.single_eq_same] at h'
  have hu := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (h'.symm ▸ isUnit_one)
  exact hu.imp isUnit_of_mul_isUnit_left isUnit_of_mul_isUnit_left

private lemma exists_quadratic_of_unit_coordinate (c : Basis (Fin 2) R A)
    (hc : IsUnit (Algebra.discr R c)) (h : IsUnit (c.repr 1 0)) :
    ∃ a b : R, IsUnit (4 * a + b ^ 2) ∧ Nonempty (QuadraticAlgebra R a b ≃ₐ[R] A) := by
  let u := h.unit
  have hu : (u : R) = c.repr 1 0 := h.unit_spec
  let x := c 1
  have coords (s t : R) :
      c.repr (s • (1 : A) + t • x) 0 = s * (u : R) ∧
      c.repr (s • (1 : A) + t • x) 1 = s * c.repr 1 1 + t := by
    simp [x, hu]
  have write (y : A) : ∃ s t : R, s • (1 : A) + t • x = y := by
    let s := c.repr y 0 * (↑u⁻¹ : R)
    let t := c.repr y 1 - s * c.repr 1 1
    refine ⟨s, t, c.repr.injective ?_⟩
    ext i
    fin_cases i
    · change c.repr (s • 1 + t • x) 0 = c.repr y 0
      rw [(coords s t).1]
      simp [s, mul_assoc]
    · change c.repr (s • 1 + t • x) 1 = c.repr y 1
      rw [(coords s t).2]
      simp [t]
  obtain ⟨a, b, hab⟩ := write (x * x)
  let f : QuadraticAlgebra R a b →ₐ[R] A := QuadraticAlgebra.lift ⟨x, hab.symm⟩
  have hf (z : QuadraticAlgebra R a b) : f z = z.re • 1 + z.im • x := rfl
  have hb : Function.Bijective f := by
    constructor
    · intro y z hyz
      have hre : y.re = z.re := by
        apply h.mul_right_cancel
        rw [← hu, ← (coords y.re y.im).1, ← (coords z.re z.im).1, ← hf, ← hf, hyz]
      have him : y.im = z.im := by
        apply add_left_cancel (a := z.re * c.repr 1 1)
        rw [← hre, ← (coords y.re y.im).2, ← hf, hyz, hf, (coords z.re z.im).2, hre]
      exact QuadraticAlgebra.ext hre him
    · intro y
      obtain ⟨s, t, hst⟩ := write y
      exact ⟨⟨s, t⟩, hst⟩
  let e := AlgEquiv.ofBijective f hb
  let d := (QuadraticAlgebra.basis a b).map e.toLinearEquiv
  have hd := unit_discr_of_basis c d hc
  change IsUnit (Algebra.discr R (e ∘ QuadraticAlgebra.basis a b)) at hd
  rw [← Algebra.discr_eq_discr_of_algEquiv (QuadraticAlgebra.basis a b) e,
    quadratic_discr] at hd
  exact ⟨a, b, hd, ⟨e⟩⟩

end Quadratic

private lemma exists_quadratic {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalRing R] (h : IsRankTwoUnitDiscr R A) :
    ∃ a b : R, IsUnit (4 * a + b ^ 2) ∧ Nonempty (QuadraticAlgebra R a b ≃ₐ[R] A) := by
  obtain ⟨c, hc⟩ := h
  rcases unit_coordinate_of_one c with h0 | h1
  · exact exists_quadratic_of_unit_coordinate c hc h0
  · let d := c.reindex (Equiv.swap 0 1)
    apply exists_quadratic_of_unit_coordinate d (unit_discr_of_basis c d hc)
    simpa [d, Basis.repr_reindex_apply, Equiv.swap_apply_left] using h1

section Etale

open Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private noncomputable def quadraticPair (a b : R) : StandardEtalePair R where
  f := X ^ 2 - (C b * X + C a)
  monic_f := monic_X_pow_sub degree_linear_lt
  g := derivative (X ^ 2 - (C b * X + C a))
  cond := ⟨1, 0, 1, by simp⟩

private lemma quadraticPair_aeval_eq_zero (a b : R) (x : A) :
    aeval x (quadraticPair a b).f = 0 ↔ x * x = a • 1 + b • x := by
  simp [quadraticPair, sub_eq_zero, pow_two, Algebra.smul_def, add_comm]

private lemma quadraticPair_aeval_g (a b : R) (x : A) :
    aeval x (quadraticPair a b).g = 2 * x - algebraMap R A b := by
  simp [quadraticPair, one_add_one_eq_two, map_ofNat]

private lemma derivative_isUnit {a b : R} {x : A}
    (hx : x * x = a • 1 + b • x) (h : IsUnit (4 * a + b ^ 2)) :
    IsUnit (2 * x - algebraMap R A b) := by
  have hs : (2 * x - algebraMap R A b) ^ 2 = algebraMap R A (4 * a + b ^ 2) := by
    simp only [Algebra.smul_def, mul_one] at hx
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination 4 * hx
  exact (isUnit_pow_iff two_ne_zero).mp (hs ▸ h.map (algebraMap R A))

-- A unit discriminant makes the derivative invertible at the generating root.
private lemma quadratic_formallyEtale (a b : R) (h : IsUnit (4 * a + b ^ 2)) :
    Algebra.FormallyEtale R (QuadraticAlgebra R a b) := by
  let P := quadraticPair a b
  let x : QuadraticAlgebra R a b := ω
  have hx : x * x = a • 1 + b • x := QuadraticAlgebra.omega_mul_omega_eq_add
  have hmap : P.HasMap x := by
    exact ⟨(quadraticPair_aeval_eq_zero a b x).mpr hx,
      (quadraticPair_aeval_g a b x).symm ▸ derivative_isUnit hx h⟩
  let f := P.lift x hmap
  let g : QuadraticAlgebra R a b →ₐ[R] P.Ring :=
    QuadraticAlgebra.lift ⟨P.X, (quadraticPair_aeval_eq_zero a b P.X).mp P.hasMap_X.1⟩
  have hg : g x = P.X := by simp [g, x]
  have hf : f P.X = x := P.lift_X x hmap
  have hfg : f.comp g = AlgHom.id R (QuadraticAlgebra R a b) :=
    QuadraticAlgebra.algHom_ext (by change f (g x) = x; rw [hg, hf])
  have hgf : g.comp f = AlgHom.id R P.Ring :=
    P.hom_ext (by change g (f P.X) = P.X; rw [hf, hg])
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofAlgHom f g hfg hgf)

end Etale

section Lifting

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

-- Uniqueness across square-zero ideals iterates to uniqueness across nilpotent ideals.
private lemma nilpotent_comp_injective [Algebra.FormallyUnramified R A]
    (I : Ideal B) (hI : IsNilpotent I) :
    Function.Injective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] B) → A →ₐ[R] B ⧸ I) := by
  revert ‹Algebra R B›
  apply Ideal.IsNilpotent.induction_on (S := B) I hI
  · intro B _ I hI _
    exact Algebra.FormallyUnramified.comp_injective I hI
  · intro B _ I J hIJ h₁ h₂ _ f g h
    apply h₁
    apply h₂
    ext x
    let e := (DoubleQuot.quotQuotEquivQuotSup I J).trans
      (Ideal.quotEquivOfEq (sup_eq_right.mpr hIJ))
    apply e.injective
    exact AlgHom.congr_fun h x

private lemma lift_reduction_equiv [Algebra.FormallyEtale R A] [Algebra.FormallyEtale R B]
    (I : Ideal A) (J : Ideal B) (hI : IsNilpotent I) (hJ : IsNilpotent J)
    (e : (A ⧸ I) ≃ₐ[R] (B ⧸ J)) : Nonempty (A ≃ₐ[R] B) := by
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift J hJ
    (e.toAlgHom.comp (Ideal.Quotient.mkₐ R I))
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift I hI
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J))
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply nilpotent_comp_injective J hJ
    rw [← AlgHom.comp_assoc, hf, AlgHom.comp_assoc, hg, ← AlgHom.comp_assoc]
    simp
  · apply nilpotent_comp_injective I hI
    rw [← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc]
    simp

end Lifting

private noncomputable def reductionCongr (p : ℕ) {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) : Reduction p A ≃+* Reduction p B :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

private lemma rank_two_rigidity (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod (p ^ n)) A]
    [Algebra (ZMod (p ^ n)) B] (hA : IsRankTwoUnitDiscr (ZMod (p ^ n)) A)
    (hB : IsRankTwoUnitDiscr (ZMod (p ^ n)) B) :
    Nonempty (A ≃ₐ[ZMod (p ^ n)] B) ↔ Nonempty (Reduction p A ≃+* Reduction p B) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨reductionCongr p e.toRingEquiv⟩
  · rintro ⟨e⟩
    let R := ZMod (p ^ n)
    let : IsLocalRing R := base_local p n hn
    obtain ⟨a, b, hab, ⟨eA⟩⟩ := exists_quadratic hA
    obtain ⟨c, d, hcd, ⟨eB⟩⟩ := exists_quadratic hB
    let : Algebra.FormallyEtale R (QuadraticAlgebra R a b) := quadratic_formallyEtale a b hab
    let : Algebra.FormallyEtale R (QuadraticAlgebra R c d) := quadratic_formallyEtale c d hcd
    let : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_equiv eA
    let : Algebra.FormallyEtale R B := Algebra.FormallyEtale.of_equiv eB
    let e' : Reduction p A ≃ₐ[R] Reduction p B :=
      { e with
        commutes' := fun r => RingHom.congr_fun
          (RingHom.ext_zmod (e.toRingHom.comp (algebraMap R (Reduction p A)))
            (algebraMap R (Reduction p B))) r }
    exact lift_reduction_equiv _ _
      (nilpotent_reduction_ideal p n A) (nilpotent_reduction_ideal p n B) e'

section Residue

private def quadraticMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    QuadraticAlgebra R a b →+* QuadraticAlgebra S (f a) (f b) where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := QuadraticAlgebra.ext (map_zero f) (map_zero f)
  map_one' := QuadraticAlgebra.ext (map_one f) (map_zero f)
  map_add' _ _ := QuadraticAlgebra.ext (map_add f _ _) (map_add f _ _)
  map_mul' _ _ := QuadraticAlgebra.ext (by simp) (by simp)

private noncomputable def quadraticReduction (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (a b : ZMod (p ^ n)) :
    Reduction p (QuadraticAlgebra (ZMod (p ^ n)) a b) ≃+*
      QuadraticAlgebra (ZMod p) (reduceBase p n hn a) (reduceBase p n hn b) := by
  let f := reduceBase p n hn
  let F := quadraticMap f a b
  have hsur := ZMod.ringHom_surjective f
  have hF : Function.Surjective F := by
    rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := hsur x
    obtain ⟨v, rfl⟩ := hsur y
    exact ⟨⟨u, v⟩, rfl⟩
  have hk : RingHom.ker F = Ideal.span {(p : QuadraticAlgebra (ZMod (p ^ n)) a b)} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hz
      have mem (x : ZMod (p ^ n)) (hx : f x = 0) : (p : ZMod (p ^ n)) ∣ x := by
        rwa [← Ideal.mem_span_singleton, ← reduceBase_ker p n hn, RingHom.mem_ker]
      obtain ⟨u, hu⟩ := mem z.re (congrArg QuadraticAlgebra.re hz)
      obtain ⟨v, hv⟩ := mem z.im (congrArg QuadraticAlgebra.im hz)
      refine ⟨⟨u, v⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa using hu
      · simpa using hv
    · rintro ⟨u, hu⟩
      have hp : (p : QuadraticAlgebra (ZMod p) (f a) (f b)) = 0 :=
        QuadraticAlgebra.ext (ZMod.natCast_self p) rfl
      rw [hu, map_mul, map_natCast, hp, zero_mul]
  exact (Ideal.quotEquivOfEq hk.symm).trans (F.quotientKerEquivOfSurjective hF)

private lemma split_quadratic {K : Type*} [Field K] (a b r : K)
    (hr : r * r = a + b * r) (hd : IsUnit (4 * a + b ^ 2)) :
    Nonempty (QuadraticAlgebra K a b ≃+* K × K) := by
  let s := b - r
  have hs : s * s = a + b * s := by
    dsimp [s]
    linear_combination hr
  have hrs : r ≠ s := by
    have hu : IsUnit (2 * r - b) := derivative_isUnit (R := K) (A := K)
      (by simpa [smul_eq_mul] using hr) hd
    intro h
    apply hu.ne_zero
    dsimp [s] at h
    linear_combination h
  let f : QuadraticAlgebra K a b →ₐ[K] K :=
    QuadraticAlgebra.lift ⟨r, by simpa [smul_eq_mul] using hr⟩
  let g : QuadraticAlgebra K a b →ₐ[K] K :=
    QuadraticAlgebra.lift ⟨s, by simpa [smul_eq_mul] using hs⟩
  let F := f.prod g
  have hF (z : QuadraticAlgebra K a b) : F z = (z.re + z.im * r, z.re + z.im * s) := by
    change (z.re • (1 : K) + z.im • r, z.re • (1 : K) + z.im • s) = _
    simp [smul_eq_mul]
  refine ⟨(AlgEquiv.ofBijective F ⟨?_, ?_⟩).toRingEquiv⟩
  · intro x y h
    rw [hF, hF] at h
    have h₁ : x.re + x.im * r = y.re + y.im * r := congrArg Prod.fst h
    have h₂ : x.re + x.im * s = y.re + y.im * s := congrArg Prod.snd h
    have hm : (x.im - y.im) * (r - s) = 0 := by linear_combination h₁ - h₂
    have hi := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hrs))
    exact QuadraticAlgebra.ext (by simpa [hi] using h₁) hi
  · rintro ⟨x, y⟩
    let t := (x - y) / (r - s)
    have ht : t * (r - s) = x - y := div_mul_cancel₀ _ (sub_ne_zero.mpr hrs)
    refine ⟨⟨x - t * r, t⟩, ?_⟩
    rw [hF]
    apply Prod.ext
    · change x - t * r + t * r = x
      ring
    · change x - t * r + t * s = y
      linear_combination -ht

private lemma rank_two_reduction (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) {A : Type}
    [CommRing A] [Algebra (ZMod (p ^ n)) A] (h : IsRankTwoUnitDiscr (ZMod (p ^ n)) A) :
    Nonempty (Reduction p A ≃+* ZMod p × ZMod p) ∨
      Nonempty (Reduction p A ≃+* GaloisField p 2) := by
  let : IsLocalRing (ZMod (p ^ n)) := base_local p n hn
  obtain ⟨a, b, hab, ⟨e⟩⟩ := exists_quadratic h
  let f := reduceBase p n hn
  let a' := f a
  let b' := f b
  let E : Reduction p A ≃+* QuadraticAlgebra (ZMod p) a' b' :=
    (reductionCongr p e.symm.toRingEquiv).trans (quadraticReduction p n hn a b)
  have hd : IsUnit (4 * a' + b' ^ 2) := by
    simpa only [a', b', map_add, map_mul, map_pow, map_ofNat] using hab.map f
  by_cases hr : ∃ r : ZMod p, r ^ 2 = a' + b' * r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨es⟩ := split_quadratic a' b' r (by simpa [pow_two] using hr) hd
    exact Or.inl ⟨E.trans es⟩
  · let : Fact (∀ r : ZMod p, r ^ 2 ≠ a' + b' * r) := ⟨fun r hr' => hr ⟨r, hr'⟩⟩
    let Q := QuadraticAlgebra (ZMod p) a' b'
    let : Field Q := inferInstanceAs (Field (QuadraticAlgebra (ZMod p) a' b'))
    let : Finite Q := Finite.of_equiv _ (QuadraticAlgebra.equivProd a' b').symm
    have hc : Nat.card Q = p ^ 2 := by
      rw [Nat.card_congr (QuadraticAlgebra.equivProd a' b'), Nat.card_prod]
      simp [pow_two]
    exact Or.inr ⟨E.trans (GaloisField.algEquivGaloisField p 2 hc).toRingEquiv⟩

end Residue

end OMA.S_mo_133905

theorem OMA.solution : type_of% @OMA.S_mo_133905.main := by
  intro p n hp hn
  constructor
  · intro A _ _ hA
    exact OMA.S_mo_133905.rank_two_reduction p n hn hA
  · intro A B _ _ _ _ hA hB
    exact OMA.S_mo_133905.rank_two_rigidity p n hn hA hB
