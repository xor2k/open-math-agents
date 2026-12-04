import OMAStatements.S_mo_296768

open OMA.S_mo_296768

lemma mo296768_denominator {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (m : Ideal R) (u : K)
    [Module.Flat R (Algebra.adjoin R ({u} : Set K))]
    (h : (1 : Algebra.adjoin R ({u} : Set K)) ∉ m.map (algebraMap R _)) :
    ∃ r s : R, s ∉ m ∧ u * algebraMap R K s = algebraMap R K r := by
  classical
  let S := Algebra.adjoin R ({u} : Set K)
  let z : S := ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R u
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).2 hb₀
  have he : u * algebraMap R K b = algebraMap R K a :=
    (eq_div_iff hbK).mp hab.symm
  let f : Fin 2 → R := ![a, -b]
  let x : Fin 2 → S := ![1, z]
  have hxz : ∑ i, f i • x i = 0 := by
    simp only [Fin.sum_univ_two, f, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Subtype.ext
    simp only [Algebra.smul_def, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_algebraMap, Subalgebra.coe_one, Subalgebra.coe_zero]
    change algebraMap R K a * 1 + algebraMap R K (-b) * u = 0
    rw [map_neg, neg_mul, mul_one, mul_comm (algebraMap R K b) u, he, add_neg_cancel]
  have ht := Module.Flat.iff_forall_isTrivialRelation.mp
    (inferInstance : Module.Flat R S) hxz
  obtain ⟨k, c, y, hxy, hc⟩ := ht
  have h₁ : (1 : S) = ∑ j : Fin k, c 0 j • y j := hxy 0
  have hc' (j : Fin k) : a * c 0 j = b * c 1 j := by
    specialize hc j
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_mul, ← sub_eq_add_neg] at hc
    exact sub_eq_zero.mp hc
  by_contra hn
  push Not at hn
  apply h
  change (1 : S) ∈ m.map (algebraMap R S)
  rw [h₁]
  apply Ideal.sum_mem
  intro j hj
  have hh : u * algebraMap R K (c 0 j) = algebraMap R K (c 1 j) := by
    apply mul_left_cancel₀ hbK
    calc
      algebraMap R K b * (u * algebraMap R K (c 0 j)) =
          algebraMap R K a * algebraMap R K (c 0 j) := by
            rw [← mul_assoc, mul_comm (algebraMap R K b) u, he]
      _ = algebraMap R K b * algebraMap R K (c 1 j) := by
            rw [← map_mul, ← map_mul, hc' j]
  have hjm : c 0 j ∈ m := by
    by_contra hnot
    exact hn (c 1 j) (c 0 j) hnot hh
  rw [Algebra.smul_def, mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hjm)

lemma mo296768_polynomial {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (m : Ideal R) [m.IsPrime] (u : K)
    (h : (1 : Algebra.adjoin R ({u} : Set K)) ∈ m.map (algebraMap R _)) :
    ∃ p : Polynomial R, Polynomial.aeval u p = 0 ∧ p.coeff 0 ∉ m := by
  let S := Algebra.adjoin R ({u} : Set K)
  let z : S := ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  let e : Polynomial R →+* S := (Polynomial.aeval z).toRingHom
  have he : Function.Surjective e := by
    intro y
    have hy := y.property
    change (y : K) ∈ Algebra.adjoin R ({u} : Set K) at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, hp⟩ := hy
    refine ⟨p, Subtype.ext ?_⟩
    change ((Polynomial.aeval z p : S) : K) = (y : K)
    rw [Polynomial.aeval_subalgebra_coe]
    exact hp
  let J := RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk m))
  have hle : m.map (algebraMap R S) ≤ J.map e := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have hC : Polynomial.C a ∈ J := by
      change (Polynomial.C a).map (Ideal.Quotient.mk m) = 0
      rw [Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hm := Ideal.mem_map_of_mem e hC
    simpa [e] using hm
  obtain ⟨q, hq, hqe⟩ := (Ideal.mem_map_iff_of_surjective e he).mp (hle h)
  have hc : q.coeff 0 ∈ m := by
    change q.map (Ideal.Quotient.mk m) = 0 at hq
    have hh := congrArg (fun p : Polynomial (R ⧸ m) => p.coeff 0) hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [Polynomial.coeff_map,
      Polynomial.coeff_zero] using hh)
  have hq1 : Polynomial.aeval u q = 1 := by
    have hh := congrArg (fun x : S => (x : K)) hqe
    change ((Polynomial.aeval z q : S) : K) = 1 at hh
    rwa [Polynomial.aeval_subalgebra_coe] at hh
  refine ⟨q - 1, by simp [hq1], ?_⟩
  intro hmem
  have hh : q.coeff 0 - 1 ∈ m := by simpa using hmem
  have h1 : (1 : R) ∈ m := by simpa using m.sub_mem hc hh
  have htop : m = ⊤ := Ideal.eq_top_of_isUnit_mem m h1 isUnit_one
  exact (inferInstance : m.IsPrime).ne_top htop

lemma mo296768_inverse_integral {R A K : Type*} [CommRing R] [CommRing A] [Nontrivial A]
    [Field K] [Algebra R A] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    (u : K) (hu : u ≠ 0) (p : Polynomial R)
    (hp : Polynomial.aeval u p = 0) (hc : IsUnit (algebraMap R A (p.coeff 0))) :
    IsIntegral A u⁻¹ := by
  let q := p.map (algebraMap R A)
  have he : q.eval₂ (algebraMap A K) u = 0 := by
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    exact hp
  have hcoeff : IsUnit (q.coeff 0) := by simpa [q, Polynomial.coeff_map] using hc
  have ht : q.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hcoeff.ne_zero)
  have hl : IsUnit q.reverse.leadingCoeff := by
    rwa [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, ht]
  letI : Invertible u := invertibleOfNonzero hu
  have hv := Polynomial.eval₂_reverse_mul_pow (algebraMap A K) u q
  rw [invOf_eq_inv, he] at hv
  have hz : q.reverse.eval₂ (algebraMap A K) u⁻¹ = 0 :=
    (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hu)
  obtain ⟨a, ha⟩ := hl
  have hai : (↑(a⁻¹) : A) * q.reverse.leadingCoeff = 1 := by rw [← ha]; simp
  refine ⟨Polynomial.C (↑(a⁻¹) : A) * q.reverse,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one hai, ?_⟩
  simp [Polynomial.eval₂_mul, hz]

set_option maxHeartbeats 1000000 in
lemma mo296768_proper {R A K : Type*} [CommRing R] [CommRing A] [Field K]
    [Algebra R A] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    (m : Ideal R) (n : Ideal A) [n.IsPrime] (hm : m ≤ n.comap (algebraMap R A))
    (u : K) (hu : IsIntegral A u) (hinj : Function.Injective (algebraMap A K)) :
    (1 : Algebra.adjoin R ({u} : Set K)) ∉ m.map (algebraMap R _) := by
  let S := Algebra.adjoin R ({u} : Set K)
  let T := Algebra.adjoin A ({u} : Set K)
  letI : Algebra.IsIntegral A T := Algebra.IsIntegral.adjoin (by
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx] using hu)
  obtain ⟨q, _, hq, hqn⟩ := Ideal.exists_ideal_over_prime_of_isIntegral n
    (⊥ : Ideal T) (by
      intro a ha
      change algebraMap A T a = 0 at ha
      have hzero : algebraMap A K a = 0 := congrArg (fun x : T => (x : K)) ha
      have ha' : a = 0 := hinj (by simpa using hzero)
      simpa [ha'] using n.zero_mem)
  have hST : S ≤ T.restrictScalars R := Algebra.adjoin_le (by
    intro x hx
    exact Algebra.subset_adjoin hx)
  let i : S →ₐ[R] T := Subalgebra.inclusion hST
  have hle : m.map (algebraMap R S) ≤ q.comap i := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have hh : algebraMap R A a ∈ q.comap (algebraMap A T) := by
      rw [hqn]
      exact hm ha
    change i (algebraMap R S a) ∈ q
    rw [i.commutes, IsScalarTower.algebraMap_apply R A T]
    exact hh
  intro h
  have h1 : (1 : T) ∈ q := by
    have hh := hle h
    change i 1 ∈ q at hh
    simpa using hh
  exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one)

theorem OMA.solution : type_of% @OMA.S_mo_296768.main := by
  classical
  intro R _ _ K _ _ _ h m _
  let A := Localization.AtPrime m
  have hunit (s : m.primeCompl) : IsUnit (algebraMap R K s.val) := by
    apply isUnit_iff_ne_zero.mpr
    intro hs
    have hzero : (s : R) = 0 := (IsFractionRing.injective R K) (by simpa using hs)
    exact s.property (hzero ▸ m.zero_mem)
  let φ : A →+* K := IsLocalization.lift hunit
  letI : Algebra A K := φ.toAlgebra
  have hφ (r : R) : φ (algebraMap R A r) = algebraMap R K r :=
    IsLocalization.lift_eq hunit r
  letI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (fun r => (hφ r).symm)
  have hinj : Function.Injective φ := by
    apply (IsLocalization.lift_injective_iff hunit).mpr
    intro r s
    exact ⟨fun hrs => by simpa only [hφ] using congrArg φ hrs,
      fun hrs => congrArg (algebraMap R A) (IsFractionRing.injective R K hrs)⟩
  have hrat (u : K)
      (hu : (1 : Algebra.adjoin R ({u} : Set K)) ∉ m.map (algebraMap R _)) :
      ∃ z : A, φ z = u := by
    letI := h u
    obtain ⟨r, s, hs, hrs⟩ := mo296768_denominator m u hu
    let t : m.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' A r t, ?_⟩
    apply mul_right_cancel₀ (hunit t).ne_zero
    rw [hrs, ← hφ r, ← hφ s, ← map_mul, IsLocalization.mk'_spec]
  have hor (u : K) (hu : u ≠ 0) : (∃ z : A, φ z = u) ∨ ∃ z : A, φ z = u⁻¹ := by
    by_cases hmem : (1 : Algebra.adjoin R ({u} : Set K)) ∈ m.map (algebraMap R _)
    · right
      obtain ⟨p, hp, hc⟩ := mo296768_polynomial m u hmem
      have hi : IsIntegral A u⁻¹ := mo296768_inverse_integral u hu p hp
        (IsLocalization.map_units A (⟨p.coeff 0, hc⟩ : m.primeCompl))
      apply hrat
      apply mo296768_proper m (IsLocalRing.maximalIdeal A) _ u⁻¹ hi hinj
      exact Ideal.map_le_iff_le_comap.mp (le_of_eq (IsLocalization.AtPrime.map_eq_maximalIdeal m A))
    · exact Or.inl (hrat u hmem)
  letI : PreValuationRing A := ⟨by
    intro a b
    by_cases ha : a = 0
    · exact ⟨0, Or.inr (by simp [ha])⟩
    by_cases hb : b = 0
    · exact ⟨0, Or.inl (by simp [hb])⟩
    have haK := (map_ne_zero_iff φ hinj).2 ha
    have hbK := (map_ne_zero_iff φ hinj).2 hb
    rcases hor (φ b / φ a) (div_ne_zero hbK haK) with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨z, Or.inl (hinj ?_)⟩
      rw [map_mul, hz, mul_div_cancel₀ _ haK]
    · refine ⟨z, Or.inr (hinj ?_)⟩
      rw [map_mul, hz, inv_div, mul_div_cancel₀ _ hbK]⟩
  exact ValuationRing.mk
