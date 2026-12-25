import OMAStatements.S_mo_423043

/-!
# What genuine equivariant K-theory sees and Borel equivariant K-theory does not

Source: https://mathoverflow.net/questions/423043
Credit: @Kay0k1
-/

namespace Mo423043

open OMA.S_mo_423043 Polynomial

section

variable (K : Type) [CommRing K]

lemma lineBundle_val : (lineBundle K : PowerSeries K) = 1 + PowerSeries.X := IsUnit.unit_spec _

lemma toBorel_poly (p : K[X]) : toBorel K (toLaurent p) = ((taylor 1 p : K[X]) : PowerSeries K) := by
  rw [toBorel, LaurentPolynomial.eval₂_toLaurent, lineBundle_val, ← eval₂_C_X_eq_coe, taylor_apply,
    eval₂_comp]
  simp [add_comm]

lemma toBorel_T (n : ℤ) : toBorel K (LaurentPolynomial.T n) = ((lineBundle K ^ n : (PowerSeries K)ˣ) :
    PowerSeries K) := by
  rw [toBorel, LaurentPolynomial.eval₂_T]

lemma toBorel_inj : Function.Injective (toBorel K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, g, hg⟩ := f.exists_T_pow
  have h1 : toBorel K (toLaurent g) = 0 := by rw [hg, map_mul, hf, zero_mul]
  rw [toBorel_poly] at h1
  have h2 : taylor 1 g = 0 := by
    apply Polynomial.coe_injective K
    simpa using h1
  have h3 : g = 0 := taylor_injective 1 (by simpa using h2)
  rw [h3, map_zero] at hg
  have h4 : f * LaurentPolynomial.T n * LaurentPolynomial.T (-n) = 0 := by rw [← hg, zero_mul]
  rwa [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at h4

lemma toBorel_C (a : K) : toBorel K (LaurentPolynomial.C a) = PowerSeries.C a := by
  rw [toBorel, LaurentPolynomial.eval₂_C]

end

lemma not_surj : ¬ Function.Surjective (toBorel ℤ) := by
  intro h
  have hu : IsUnit (1 + PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  obtain ⟨f, hf⟩ := h s
  have h1 : toBorel ℤ ((1 + (LaurentPolynomial.T 1 - 1) ^ 2) * f) = toBorel ℤ 1 := by
    rw [map_mul, hf, map_one, map_add, map_pow, map_sub, map_one, toBorel_T, zpow_one, lineBundle_val,
      add_sub_cancel_left, hs]
  have h2 := toBorel_inj ℤ h1
  have hne : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h3 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 _ hne)) h2
  rw [map_mul, map_one, map_add, map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_mk0, add_sub_cancel_left, Complex.I_sq] at h3
  simp at h3

lemma euler_neg (K : Type) [CommRing K] (n : ℤ) : Associated (euler K (-n)) (euler K n) := by
  have hT : LaurentPolynomial.T n * LaurentPolynomial.T (-n) = (1 : LaurentPolynomial K) := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hu : IsUnit (-LaurentPolynomial.T n : LaurentPolynomial K) :=
    (IsUnit.of_mul_eq_one _ hT).neg
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, euler, euler]
  linear_combination -hT

lemma borel_euler_nat (n : ℕ) (hn : n ≠ 0) :
    Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  have h1 : toBorel ℂ (euler ℂ n) =
      (∑ i ∈ Finset.range n, (1 + PowerSeries.X : PowerSeries ℂ) ^ i) * PowerSeries.X := by
    have h := geom_sum_mul (1 + PowerSeries.X : PowerSeries ℂ) n
    rw [add_sub_cancel_left] at h
    rw [h, euler, map_sub, map_one, toBorel_T, zpow_natCast, Units.val_pow_eq_pow_val, lineBundle_val]
  have hu : IsUnit (∑ i ∈ Finset.range n, (1 + PowerSeries.X : PowerSeries ℂ) ^ i) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hn])
  rw [h1]
  exact associated_unit_mul_left _ _ hu

lemma borel_euler (n : ℤ) (hn : n ≠ 0) : Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    exact borel_euler_nat _ (Int.natAbs_ne_zero.2 hn)
  · rw [h]
    exact ((euler_neg ℂ _).map (toBorel ℂ)).trans (borel_euler_nat _ (Int.natAbs_ne_zero.2 hn))

lemma dvd_of_dvd {m n : ℤ} (h : euler ℂ m ∣ euler ℂ n) : m ∣ n := by
  by_cases hm : m = 0
  · subst hm
    have h0 : euler ℂ 0 = 0 := by simp [euler]
    rw [h0, zero_dvd_iff] at h
    by_contra hn
    have h1 := borel_euler n (fun h => hn (h ▸ dvd_refl _))
    rw [h, map_zero] at h1
    exact PowerSeries.X_ne_zero ((associated_zero_iff_eq_zero _).1 h1.symm)
  · have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
    have hz := Complex.isPrimitiveRoot_exp m.natAbs hm'
    set z := Complex.exp (2 * Real.pi * Complex.I / (m.natAbs : ℂ)) with hzdef
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have h1 := map_dvd (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz0)) h
    have ev : ∀ k : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz0) (euler ℂ k)
        = z ^ k - 1 := by
      intro k
      rw [euler, map_sub, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [ev, ev, (hz.zpow_eq_one_iff_dvd m).2 (Int.natAbs_dvd.2 (dvd_refl m)), sub_self,
      zero_dvd_iff, sub_eq_zero, hz.zpow_eq_one_iff_dvd] at h1
    exact Int.natAbs_dvd.1 h1

lemma euler_iff (m n : ℤ) : Associated (euler ℂ m) (euler ℂ n) ↔ m = n ∨ m = -n := by
  constructor
  · intro h
    exact Int.natAbs_eq_natAbs_iff.1
      (Int.natAbs_eq_of_dvd_dvd (dvd_of_dvd h.dvd) (dvd_of_dvd h.symm.dvd))
  · rintro (rfl | rfl)
    · exact Associated.refl _
    · exact euler_neg ℂ n

section

variable {n : ℕ}

lemma monic (hn : 0 < n) : (X ^ n - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hn.ne'

lemma mem_pow_iff (k : ℕ) (x : RepCyclic n) : x ≡ 0 [SMOD (augmentation n ^ k • ⊤ :
    Submodule (RepCyclic n) (RepCyclic n))] ↔ (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) ^ k ∣ x := by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, augmentation, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

lemma not_haus (hn : 0 < n) (h : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n) :
    ¬ IsHausdorff (augmentation n) (RepCyclic n) := by
  intro H
  have h1 : eval 1 (cyclotomic n ℤ) = 1 := eval_one_cyclotomic_not_prime_pow h
  obtain ⟨q, hq⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have h2 : (X - C 1 : ℤ[X]) ∣ 1 - cyclotomic n ℤ := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, h1, eval_one, sub_self]
  obtain ⟨r, hr⟩ := h2
  have hz : AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) q = 0 := by
    apply H.haus'
    intro k
    rw [mem_pow_iff]
    refine ⟨AdjoinRoot.mk _ (r ^ k * q), ?_⟩
    have e1 : AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1 = AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) (X - C 1) := by
      simp
    have e2 : AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) (cyclotomic n ℤ) * AdjoinRoot.mk _ q = 0 := by
      rw [← map_mul, ← hq, AdjoinRoot.mk_self]
    have e3 : AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) ((X - C 1) * r) * AdjoinRoot.mk _ q
        = AdjoinRoot.mk _ q := by
      rw [← hr, map_sub, map_one, sub_mul, e2, one_mul, sub_zero]
    rw [e1, map_mul, map_pow, ← mul_assoc, ← mul_pow, ← map_mul]
    clear e1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, e3, ← ih]
  rw [AdjoinRoot.mk_eq_zero, hq] at hz
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact (monic hn).ne_zero (by rw [hq, mul_zero])
  have h3 := natDegree_le_of_dvd hz hq0
  rw [natDegree_mul (cyclotomic_ne_zero n ℤ) hq0, natDegree_cyclotomic] at h3
  have := Nat.totient_pos.2 hn
  omega

lemma haus {p a : ℕ} (hp : p.Prime) (hn : p ^ a = n) : IsHausdorff (augmentation n) (RepCyclic n) := by
  have hn0 : 0 < n := hn ▸ pow_pos hp.pos a
  refine ⟨fun x hx => ?_⟩
  set t : RepCyclic n := AdjoinRoot.root (X ^ n - 1 : ℤ[X]) with ht
  have h1 : t ^ n = 1 := by
    have h := AdjoinRoot.mk_self (f := (X ^ n - 1 : ℤ[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
    exact h
  have h2 : (p : RepCyclic n) ∣ (t - 1) ^ n := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp t (-1) a
    rw [hn, h1, ← sub_eq_add_neg] at hr
    have h3 : (p : RepCyclic n) ∣ 1 + (-1) ^ n := by
      rcases Nat.even_or_odd n with he | ho
      · have h4 : p = 2 := by
          have h5 : 2 ∣ p ^ a := hn ▸ he.two_dvd
          exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
            (Nat.prime_two.dvd_of_dvd_pow h5)).symm
        rw [he.neg_one_pow, h4]
        exact ⟨1, by norm_num⟩
      · rw [ho.neg_one_pow, add_neg_cancel]
        exact dvd_zero _
    rw [hr]
    exact dvd_add h3 ⟨t * -1 * r, by ring⟩
  have h3 : ∀ k : ℕ, (p : RepCyclic n) ^ k ∣ x := by
    intro k
    have h4 := (mem_pow_iff (n * k) x).1 (hx (n * k))
    rw [pow_mul] at h4
    exact (pow_dvd_pow_of_dvd h2 k).trans h4
  let b := (AdjoinRoot.powerBasis' (monic hn0)).basis
  apply b.repr.injective
  rw [map_zero]
  ext i
  have h4 : ∀ k : ℕ, ((p : ℤ) ^ k) ∣ b.repr x i := by
    intro k
    obtain ⟨y, hy⟩ := h3 k
    have h5 : x = ((p : ℤ) ^ k) • y := by
      rw [hy, zsmul_eq_mul]
      push_cast
      rfl
    rw [h5, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  apply Int.eq_zero_of_abs_lt_dvd (h4 (b.repr x i).natAbs)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self hp.one_lt

lemma cyclic_iff (hn : 0 < n) :
    Function.Injective (AdicCompletion.of (augmentation n) (RepCyclic n)) ↔ n = 1 ∨ IsPrimePow n := by
  rw [AdicCompletion.of_injective_iff]
  constructor
  · intro H
    by_contra h
    push Not at h
    refine not_haus hn (fun {p} hp k hk => ?_) H
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact h.1 (by simpa using hk.symm)
    · exact h.2 ((isPrimePow_nat_iff n).2 ⟨p, k, hp, hk0, hk⟩)
  · rintro (h | h)
    · exact haus Nat.prime_two (a := 0) (by simpa using h.symm)
    · obtain ⟨p, k, hp, -, hk⟩ := (isPrimePow_nat_iff n).1 h
      exact haus hp hk

end

end Mo423043

open OMA.S_mo_423043 Mo423043 in
theorem OMA.solution : type_of% @OMA.S_mo_423043.main := by
  refine ⟨⟨toBorel_inj ℤ, not_surj, fun f => ⟨?_, ?_⟩⟩, ⟨borel_euler, euler_iff⟩,
    fun n hn => cyclic_iff hn⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, toBorel_inj ℤ (by rw [ha, toBorel_C])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, toBorel_C ℤ a⟩
