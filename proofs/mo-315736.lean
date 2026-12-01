import OMAStatements.S_mo_315736

open OMA.S_mo_315736
open scoped Pointwise

namespace OMA

variable {p : ℕ} [Fact p.Prime]

private noncomputable def linearFactor (a : ℤ_[p]) : IwasawaAlgebra p :=
  PowerSeries.X - PowerSeries.C a

private theorem distinguished_linear (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (Polynomial.X - Polynomial.C a).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨?_⟩, Polynomial.monic_X_sub_C a⟩
  intro i hi
  rw [Polynomial.natDegree_X_sub_C] at hi
  have : i = 0 := Nat.lt_one_iff.mp hi
  subst i
  simpa using (IsLocalRing.maximalIdeal ℤ_[p]).neg_mem ha

private noncomputable def linearQuotient (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (IwasawaAlgebra p ⧸ Ideal.span {linearFactor a}) ≃ₐ[ℤ_[p]] ℤ_[p] := by
  have h : ((Polynomial.X - Polynomial.C a : Polynomial ℤ_[p]) : IwasawaAlgebra p) =
      linearFactor a := by simp [linearFactor]
  exact (Ideal.quotientEquivAlgOfEq ℤ_[p] (by rw [h])).trans
    ((distinguished_linear a ha).algEquivQuotient.symm.trans
      (Polynomial.quotientSpanXSubCAlgEquiv a))

private noncomputable def evalAt (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) : IwasawaAlgebra p →+* ℤ_[p] :=
  (linearQuotient a ha).toRingHom.comp (Ideal.Quotient.mk _)

private theorem evalAt_eq_zero_iff (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : IwasawaAlgebra p) :
    evalAt a ha f = 0 ↔ linearFactor a ∣ f := by
  change linearQuotient a ha (Ideal.Quotient.mk _ f) = 0 ↔ _
  rw [map_eq_zero_iff _ (linearQuotient a ha).injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

private theorem evalAt_C (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) (c : ℤ_[p]) :
    evalAt a ha (PowerSeries.C c) = c := by
  exact (linearQuotient a ha).commutes c

private theorem evalAt_linear (a b : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAt a ha (linearFactor b) = a - b := by
  have h := (evalAt_eq_zero_iff a ha (linearFactor a)).2 (dvd_refl _)
  rw [linearFactor, map_sub, evalAt_C, sub_eq_zero] at h
  rw [linearFactor, map_sub, evalAt_C, h]

private theorem linearFactor_prime (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) : Prime (linearFactor a) := by
  have hn : linearFactor a ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.coeff 1) h
    simp [linearFactor] at hh
  apply (Ideal.span_singleton_prime hn).mp
  have hker : RingHom.ker (evalAt a ha) = Ideal.span {linearFactor a} := by
    apply Ideal.ext
    intro f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, evalAt_eq_zero_iff]
  rw [← hker]
  exact RingHom.ker_isPrime _

/-- A nonzero series has only finitely many distinct roots in the maximal ideal. -/
private theorem exists_evalAt_ne_zero (a : ℕ → ℤ_[p]) (ha : Function.Injective a)
    (hm : ∀ n, a n ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : IwasawaAlgebra p) (hf : f ≠ 0) :
    ∃ n, evalAt (a n) (hm n) f ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨s, hs, hsf⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  let q := fun n ↦ Associates.mk (linearFactor (a n))
  have hq : Function.Injective q := by
    intro i j hij
    have hd : linearFactor (a i) ∣ linearFactor (a j) :=
      (Associates.mk_eq_mk_iff_associated.mp hij).dvd
    have he := (evalAt_eq_zero_iff (a i) (hm i) _).2 hd
    rw [evalAt_linear, sub_eq_zero] at he
    exact ha he
  have hsubset : Set.range q ⊆ Associates.mk '' (↑s.toFinset : Set (IwasawaAlgebra p)) := by
    rintro _ ⟨n, rfl⟩
    have hd := (evalAt_eq_zero_iff (a n) (hm n) f).1 (hz n)
    obtain ⟨b, hb, hnb⟩ := (linearFactor_prime (a n) (hm n)).exists_mem_multiset_dvd
      (hd.trans hsf.symm.dvd)
    exact ⟨b, by simpa using hb, (Associates.mk_eq_mk_iff_associated.mpr
      ((linearFactor_prime (a n) (hm n)).associated_of_dvd (hs b hb) hnb)).symm⟩
  exact (Set.infinite_range_of_injective hq).not_finite
    ((s.toFinset.finite_toSet.image _).subset hsubset)

private theorem zero_of_free_at_root {M : Type*} [AddCommGroup M] [Module (IwasawaAlgebra p) M]
    [Module.Finite (IwasawaAlgebra p) M] (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (f : IwasawaAlgebra p) (hf : ∀ m : M, f • m = 0) (he : evalAt a ha f ≠ 0)
    (hfree : let Q := M ⧸ (LinearMap.lsmul (IwasawaAlgebra p) M (linearFactor a)).range
             letI : Module ℤ_[p] Q := Module.compHom Q PowerSeries.C
             Module.Free ℤ_[p] Q) :
    Subsingleton M := by
  let N := (LinearMap.lsmul (IwasawaAlgebra p) M (linearFactor a)).range
  let Q := M ⧸ N
  let : Module ℤ_[p] Q := Module.compHom Q PowerSeries.C
  let : Module.Free ℤ_[p] Q := hfree
  let c := evalAt a ha f
  have hd : linearFactor a ∣ PowerSeries.C c - f := by
    apply (evalAt_eq_zero_iff a ha _).1
    rw [map_sub, evalAt_C, sub_self]
  obtain ⟨g, hg⟩ := hd
  have hN (m : M) : m ∈ N := by
    have hcm : PowerSeries.C c • m ∈ N := by
      refine ⟨g • m, ?_⟩
      rw [LinearMap.lsmul_apply, ← mul_smul, ← hg, sub_smul, hf m, sub_zero]
    have hz : c • (N.mkQ m : Q) = 0 := by
      change PowerSeries.C c • N.mkQ m = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero N).2 hcm
    exact (Submodule.Quotient.mk_eq_zero N).1 ((smul_eq_zero.mp hz).resolve_left he)
  have hle : (⊤ : Submodule (IwasawaAlgebra p) M) ≤ Ideal.span {linearFactor a} • ⊤ := by
    rw [Submodule.ideal_span_singleton_smul]
    intro m _
    obtain ⟨b, hb⟩ := hN m
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨b, Submodule.mem_top, hb⟩
  have hJ : Ideal.span {linearFactor a} ≤ (⊥ : Ideal (IwasawaAlgebra p)).jacobson := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.jacobson_bot,
      IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (linearFactor a)
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [linearFactor, IsLocalRing.mem_maximalIdeal] using ha
  have htop := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _
    (⊤ : Submodule (IwasawaAlgebra p) M) Module.Finite.fg_top hle hJ
  have hz (m : M) : m = 0 := by
    have hm : m ∈ (⊤ : Submodule (IwasawaAlgebra p) M) := Submodule.mem_top
    rwa [htop, Submodule.mem_bot] at hm
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_315736.main := by
  intro p hp _ M hM hΛ hfin htor hfree
  obtain ⟨f, hf, hf₀⟩ := Submodule.annihilator_top_inter_nonZeroDivisors htor
  have hfn : f ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hf₀
  have hfM (m : M) : f • m = 0 := Submodule.mem_annihilator.mp hf m Submodule.mem_top
  let k (n : ℕ) := n * (p - 1) + 1
  let a (n : ℕ) : ℤ_[p] := (((p + 1) ^ k n : ℕ) : ℤ_[p]) - 1
  have hprime : p.Prime := Fact.out
  have ha : Function.Injective a := by
    intro n m h
    have hpow : (p + 1) ^ k n = (p + 1) ^ k m := by
      apply Nat.cast_injective (R := ℤ_[p])
      simpa only [a, sub_add_cancel] using congrArg (fun z : ℤ_[p] ↦ z + 1) h
    have hk : k n = k m := Nat.pow_right_injective (Nat.succ_le_succ hprime.pos) hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hprime.one_lt) (Nat.add_right_cancel hk)
  have hm (n : ℕ) : a n ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    simp [a, Nat.cast_pow, Nat.cast_add]
  obtain ⟨n, hn⟩ := exists_evalAt_ne_zero a ha hm f hfn
  have hmod : Int.ModEq ((p : ℤ) - 1) (k n : ℤ) 1 := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(n : ℤ), ?_⟩
    simp only [k, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Int.natCast_sub hprime.one_lt.le]
    ring
  have hgen : (cyclotomicGeneratorValue p : ℤ_[p]) = ((p + 1 : ℕ) : ℤ_[p]) :=
    IsUnit.unit_spec _
  have hs : twistSubmodule p M (k n : ℤ) =
      (LinearMap.lsmul (IwasawaAlgebra p) M (linearFactor (a n))).range := by
    unfold twistSubmodule
    dsimp only
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hgen, ← Nat.cast_pow]
    congr 2
    simp only [linearFactor, a, map_sub, map_one]
    ring
  have h := hfree (k n : ℤ) hmod
  unfold twistFree at h
  rw [hs] at h
  have : Subsingleton M := zero_of_free_at_root (a n) (hm n) f hfM hn h
  exact Module.length_eq_zero
