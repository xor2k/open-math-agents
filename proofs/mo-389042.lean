import OMAStatements.S_mo_389042
open OMA.S_mo_389042
namespace MO389042

abbrev A (z : ℂ) := Algebra.adjoin ℤ ({z} : Set ℂ)

def gen (z : ℂ) : A z := ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩

lemma hom_ext {z : ℂ} {R : Type*} [Ring R] (f g : A z →+* R)
    (h : f (gen z) = g (gen z)) : f = g := by
  apply RingHom.ext
  intro a
  refine Algebra.adjoin_induction (p := fun x hx => f ⟨x, hx⟩ = g ⟨x, hx⟩)
    ?_ ?_ ?_ ?_ a.property
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact h
  · intro r
    change f (r : A z) = g (r : A z)
    simp
  · intro x y hx hy hx' hy'
    change f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, hx', hy']
  · intro x y hx hy hx' hy'
    change f (⟨x, hx⟩ * ⟨y, hy⟩) = g (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, hx', hy']

lemma conj_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) :
    starRingEnd ℂ z = z ^ (n - 1) := by
  have hnrm := Complex.norm_eq_one_of_pow_eq_one h hn.ne'
  have hmul := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq, hnrm] at hmul
  have hz : z ≠ 0 := by
    intro hz
    simp [hz, hn.ne'] at h
  apply mul_left_cancel₀ hz
  calc
    z * starRingEnd ℂ z = 1 := by simpa using hmul
    _ = z * z ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]; exact h.symm

def conjA {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : A z →+* A z :=
  ((starRingEnd ℂ).comp (A z).val.toRingHom).codRestrict (A z).toSubring fun a => by
    change starRingEnd ℂ (a : ℂ) ∈ A z
    refine Algebra.adjoin_induction (p := fun x _ => starRingEnd ℂ x ∈ A z)
      ?_ ?_ ?_ ?_ a.property
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx, conj_pow hn h]
      exact pow_mem (gen z).property _
    · intro r
      change starRingEnd ℂ (r : ℂ) ∈ A z
      rw [map_intCast]
      exact intCast_mem _ _
    · intro x y hx hy hx' hy'
      rw [map_add]
      exact add_mem hx' hy'
    · intro x y hx hy hx' hy'
      rw [map_mul]
      exact mul_mem hx' hy'

lemma conjA_gen {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) :
    conjA hn h (gen z) = gen z ^ (n - 1) :=
  Subtype.ext (conj_pow hn h)

lemma conjA_comm {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1)
    (f : A z →+* ℂ) (a : A z) :
    f (conjA hn h a) = starRingEnd ℂ (f a) := by
  have he : f.comp (conjA hn h) = (starRingEnd ℂ).comp f := by
    apply hom_ext
    change f (conjA hn h (gen z)) = starRingEnd ℂ (f (gen z))
    rw [conjA_gen, map_pow, conj_pow hn]
    have hg : gen z ^ n = 1 := Subtype.ext h
    rw [← map_pow, hg, map_one]
  exact DFunLike.congr_fun he a

lemma reduction {z : ℂ} {p : ℕ} (hp : p.Prime) (hz : IsPrimitiveRoot z p) :
    ∃ f : A z →+* ZMod p, f (gen z) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  have hzint := hz.isIntegral hp.pos
  have hm : minpoly ℤ z = Polynomial.cyclotomic p ℤ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [Polynomial.map_cyclotomic, ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hzint]
    change minpoly ℚ z = Polynomial.cyclotomic p ℚ
    exact (hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  let ev : Polynomial ℤ →+* A z := (Polynomial.aeval (gen z)).toRingHom
  have hs : Function.Surjective ev := by
    intro a
    have ha : (a : ℂ) ∈ (Polynomial.aeval (R := ℤ) z).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ z]
      exact a.property
    obtain ⟨P, hP⟩ := ha
    refine ⟨P, Subtype.ext ?_⟩
    exact (Polynomial.aeval_algHom_apply (A z).val (gen z) P).symm.trans hP
  let g : Polynomial ℤ →+* ZMod p := (Polynomial.aeval (1 : ZMod p)).toRingHom
  have hk : RingHom.ker ev ≤ RingHom.ker g := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have hP' : Polynomial.aeval z P = 0 := by
      change Polynomial.aeval ((A z).val (gen z)) P = 0
      rw [Polynomial.aeval_algHom_apply (A z).val (gen z) P]
      exact congrArg (fun x : A z => (x : ℂ)) hP
    have hd := minpoly.isIntegrallyClosed_dvd hzint hP'
    rw [hm] at hd
    obtain ⟨Q, rfl⟩ := hd
    have hh : g (Polynomial.cyclotomic p ℤ) = 0 := by
      change Polynomial.aeval (1 : ZMod p) (Polynomial.cyclotomic p ℤ) = 0
      rw [Polynomial.aeval_def, ← map_one (algebraMap ℤ (ZMod p)),
        Polynomial.eval₂_at_apply, Polynomial.eval_one_cyclotomic_prime]
      simp
    rw [map_mul, hh, zero_mul]
  let f := RingHom.liftOfSurjective ev hs ⟨g, hk⟩
  refine ⟨f, ?_⟩
  have hf : f.comp ev = g := by
    exact RingHom.liftOfSurjective_comp ev hs ⟨g, hk⟩
  simpa [ev, g] using DFunLike.congr_fun hf Polynomial.X

lemma totient_bound {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {x : K} {n : ℕ} (hn : 0 < n) (hx : IsPrimitiveRoot x n) :
    n.totient ≤ Module.finrank ℚ K := by
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  have he := hx.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn)
  simpa [← he, Polynomial.natDegree_cyclotomic] using minpoly.natDegree_le (A := ℚ) x
lemma order_constraint {z : ℂ} {p : ℕ} (hp : p.Prime) {K : Type*}
    [Field K] [CharZero K] [FiniteDimensional ℚ K] (hdim : Module.finrank ℚ K = p - 1)
    (j : A z →+* K) (hj : Function.Injective j) (f : A z →+* ZMod p)
    (u : A z) (hu : IsOfFinOrder u) (hf : f u = 1) : u ^ p = 1 := by
  let n := orderOf u
  have hn : 0 < n := hu.orderOf_pos
  have hprim : IsPrimitiveRoot u n := IsPrimitiveRoot.orderOf u
  have hprime : ∀ q : ℕ, q.Prime → q ∣ n → q = p := by
    intro q hq hqn
    obtain ⟨d, hd⟩ := hqn
    have hdpos : 0 < d := by
      by_contra! h
      have : d = 0 := by omega
      simp [this] at hd
      omega
    let y := u ^ d
    have hy : y ^ q = 1 := by
      rw [show y ^ q = u ^ (q * d) by rw [mul_comm, pow_mul], ← hd]
      exact hprim.pow_eq_one
    have hyne : y - 1 ≠ 0 := by
      intro hh
      have hnd : n ∣ d := hprim.dvd_of_pow_eq_one d (sub_eq_zero.mp hh)
      have := Nat.le_of_dvd hdpos hnd
      nlinarith [hq.two_le]
    have hsum : ∑ i ∈ Finset.range q, y ^ i = 0 := by
      have hgeom := geom_sum_mul y q
      rw [hy, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right hyne
    have hfy : f y = 1 := by simp [y, hf]
    have hc : (q : ZMod p) = 0 := by
      simpa [map_sum, hfy] using congrArg f hsum
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hc)).symm
  by_cases h1 : n = 1
  · have hh : u = 1 := by simpa [h1] using hprim.pow_eq_one
    simp [hh]
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
  have hpn : p ∣ n := hprime q hq hqn ▸ hqn
  obtain ⟨d, hd⟩ := hpn
  by_cases hd1 : d = 1
  · simpa [hd, hd1] using hprim.pow_eq_one
  obtain ⟨q', hq', hq'd⟩ := Nat.exists_prime_and_dvd hd1
  have hq'n : q' ∣ n := hd ▸ dvd_mul_of_dvd_right hq'd p
  have hpd : p ∣ d := hprime q' hq' hq'n ▸ hq'd
  obtain ⟨e, he⟩ := hpd
  have hne : n = e * p ^ 2 := by rw [hd, he]; ring
  have hep : 0 < e := by
    by_contra! h
    have : e = 0 := by omega
    simp [this] at hne
    omega
  have hjprim : IsPrimitiveRoot (j u) n := hprim.map_of_injective hj
  rw [hne] at hjprim
  have hp2 : IsPrimitiveRoot ((j u) ^ e) (p ^ 2) := by
    simpa [Nat.mul_div_cancel_left _ hep] using
      hjprim.pow_of_dvd hep.ne' (dvd_mul_right e (p ^ 2))
  have hb := totient_bound (pow_pos hp.pos 2) hp2
  rw [hdim, Nat.totient_prime_pow hp (by decide : 0 < 2)] at hb
  norm_num at hb
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hmul := Nat.mul_le_mul_right (p - 1) hp.two_le
  omega

end MO389042

open MO389042

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_389042.main := by
  intro p hp z hz ε
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have hzint : IsIntegral ℚ z := (hz.isIntegral hp.pos).tower_top
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzint
  letI : NumberField K := NumberField.of_module_finite ℚ K
  have hdim : Module.finrank ℚ K = p - 1 := by
    change Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {z}) = _
    rw [IntermediateField.adjoin.finrank hzint,
      ← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hle : A z ≤ K.toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.mem_adjoin_simple_self ℚ z
  let j : A z →+* K := (Subalgebra.inclusion hle).toRingHom
  have hj : Function.Injective j := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : K => (x : ℂ)) hab)
  have hzA : IsPrimitiveRoot (gen z) p := by
    exact hz.of_map_of_injective Subtype.val_injective (f := (A z).val)
  have hjint : ∀ a : A z, IsIntegral ℤ (j a) := by
    intro a
    refine Algebra.adjoin_induction (p := fun x hx => IsIntegral ℤ (j ⟨x, hx⟩))
      ?_ ?_ ?_ ?_ a.property
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact (hzA.map_of_injective hj).isIntegral hp.pos
    · intro r
      change IsIntegral ℤ (j (r : A z))
      rw [map_intCast]
      exact isIntegral_algebraMap (R := ℤ) (A := K) (x := r)
    · intro x y hx hy hx' hy'
      change IsIntegral ℤ (j (⟨x, hx⟩ + ⟨y, hy⟩))
      rw [map_add]
      exact hx'.add hy'
    · intro x y hx hy hx' hy'
      change IsIntegral ℤ (j (⟨x, hx⟩ * ⟨y, hy⟩))
      rw [map_mul]
      exact hx'.mul hy'
  let r : A z →+* NumberField.RingOfIntegers K :=
    j.codRestrict (integralClosure ℤ K).toSubring hjint
  let c := conjA hp.pos hz.pow_eq_one
  let u := ε * (Units.map c.toMonoidHom ε)⁻¹
  have hu_mul : (u : A z) * c (ε : A z) = (ε : A z) := by
    change ((u * Units.map c.toMonoidHom ε : (A z)ˣ) : A z) = _
    simp [u, mul_assoc]
  let v := Units.map r.toMonoidHom u
  have hv : v ∈ NumberField.Units.torsion K := by
    apply (NumberField.Units.mem_torsion K).mpr
    intro w
    rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.apply]
    let f : A z →+* ℂ := w.embedding.comp j
    change ‖f (u : A z)‖ = 1
    have he := congrArg f hu_mul
    rw [map_mul, conjA_comm hp.pos hz.pow_eq_one f] at he
    have hfne : f (ε : A z) ≠ 0 := by
      exact (ε.isUnit.map f).ne_zero
    have hcn : ‖starRingEnd ℂ (f (ε : A z))‖ = ‖f (ε : A z)‖ := by simp
    have hh := congrArg norm he
    rw [norm_mul, hcn] at hh
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hfne) (hh.trans (one_mul _).symm)
  have hu : IsOfFinOrder (u : A z) := by
    obtain ⟨n, hn, hvn⟩ := isOfFinOrder_iff_pow_eq_one.mp (show IsOfFinOrder v from hv)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hj ?_⟩
    rw [map_pow, map_one]
    exact congrArg (fun w : (NumberField.RingOfIntegers K)ˣ =>
      ((w : NumberField.RingOfIntegers K) : K)) hvn
  obtain ⟨f, hf⟩ := reduction hp hz
  have hfc : f.comp c = f := by
    apply hom_ext
    change f (conjA hp.pos hz.pow_eq_one (gen z)) = f (gen z)
    rw [conjA_gen, map_pow, hf, one_pow]
  have hfu : f (u : A z) = 1 := by
    have he := congrArg f hu_mul
    rw [map_mul] at he
    change f (u : A z) * (f.comp c) (ε : A z) = f (ε : A z) at he
    rw [hfc] at he
    exact mul_right_cancel₀ (ε.isUnit.map f).ne_zero (he.trans (one_mul _).symm)
  have hup := order_constraint hp hdim j hj f (u : A z) hu hfu
  have hcomplex : ((u : A z) : ℂ) ^ p = 1 := by
    exact congrArg Subtype.val hup
  obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one hcomplex
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast, he]
  exact (congrArg Subtype.val hu_mul).symm
