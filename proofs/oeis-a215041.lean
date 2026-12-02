import OMAStatements.S_oeis_a215041

open Polynomial IntermediateField Algebra
open scoped BigOperators nonZeroDivisors

namespace OMA.S_oeis_a215041

private noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))

private lemma zeta_primitive {n : ℕ} (hn : 2 ≤ n) :
    IsPrimitiveRoot (zeta n) (2 * n) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

private lemma zeta_add_inv {n : ℕ} (hn : 2 ≤ n) :
    zeta n + (zeta n)⁻¹ = ((2 * Real.cos (Real.pi / n) : ℝ) : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hz : zeta n = Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    unfold zeta
    push_cast
    congr 1
    field_simp
  rw [hz, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos]
  unfold Complex.cos
  rw [neg_mul]
  ring

private lemma integral_trace {n : ℕ} (hn : 2 ≤ n) :
    IsIntegral ℚ (2 * Real.cos (Real.pi / n)) := by
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (IsScalarTower.toAlgHom ℚ ℝ ℂ).injective).mp
  change IsIntegral ℚ (((2 * Real.cos (Real.pi / n) : ℝ) : ℂ))
  rw [← zeta_add_inv hn]
  exact (((zeta_primitive hn).isIntegral (by omega)).add
    (((zeta_primitive hn).inv).isIntegral (by omega))).tower_top

-- adapted from `OMA.polynomial_small_critical_value` in proofs/Erdos1041.exists_connected_component_contains_two_roots.lean
private lemma root_list_length (n : ℕ) : ((C n).aroots ℂ).toList.length = δ n := by
  have hs := IsAlgClosed.splits ((C n).map (algebraMap ℚ ℂ))
  simpa only [aroots_def, Multiset.length_toList,
    natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, δ] using
    hs.natDegree_eq_card_roots.symm

private lemma disc_powerBasis {n : ℕ}
    {K : Type*} [Field K] [Algebra ℚ K] (b : PowerBasis ℚ K)
    (hb : minpoly ℚ b.gen = C n) :
    algebraMap ℚ ℂ (Algebra.discr ℚ b.basis) = disc n := by
  classical
  let := b.finite
  let s := (C n).aroots ℂ
  have hs : s.toList.length = δ n := root_list_length n
  have hd : b.dim = δ n := by rw [← PowerBasis.natDegree_minpoly, hb]; rfl
  have hnd : s.toList.Nodup := by
    have hh := nodup_roots (Polynomial.Separable.map (f := algebraMap ℚ ℂ)
      (Algebra.IsSeparable.isSeparable ℚ b.gen))
    change ((minpoly ℚ b.gen).aroots ℂ).Nodup at hh
    rw [hb] at hh
    simpa [← Multiset.coe_nodup] using hh
  let e₀ := List.Nodup.getEquiv s.toList hnd
  let e₁ : {x // x ∈ s.toList} ≃ {x // x ∈ (minpoly ℚ b.gen).aroots ℂ} :=
    (Equiv.refl ℂ).subtypeEquiv (by intro x; simp [s, hb])
  let e : Fin b.dim ≃ (K →ₐ[ℚ] ℂ) :=
    (finCongr (hd.trans hs.symm)).trans (e₀.trans (e₁.trans b.liftEquiv'.symm))
  have he (i : Fin b.dim) : e i b.gen = r n (finCongr hd i) := by
    rw [r]
    change _ = s.toList.getD _ _
    change _ = s.toList.getD (finCongr (hd.trans hs.symm) i) 0
    rw [List.getD_eq_get]
    let y := e₁ (e₀ (finCongr (hd.trans hs.symm) i))
    change b.lift (y : ℂ) (mem_aroots.mp y.2).2 b.gen = _
    rw [b.lift_gen]
    rfl
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b.basis e,
    embeddingsMatrixReindex_eq_vandermonde, Matrix.det_transpose, disc]
  simp_rw [he]
  rw [← Matrix.det_reindex_self (finCongr hd).symm (Matrix.vandermonde (r n))]
  rfl

/-- The polynomial `X^d p(X + X⁻¹)` for an exponent `d` at least the degree of `p`. -/
private noncomputable def reciprocalLift {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) : R[X] :=
  MvPolynomial.aeval ![X ^ 2 + 1, X] (p.homogenize d)

private lemma reciprocalLift_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : R[X]) (d : ℕ) :
    (reciprocalLift p d).map f = reciprocalLift (p.map f) d := by
  unfold reciprocalLift
  change (Polynomial.mapRingHom f) (MvPolynomial.aeval _ _) = _
  rw [homogenize_map, MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have h₁ : (Polynomial.mapRingHom f).comp (algebraMap R R[X]) =
      (algebraMap S S[X]).comp f := by ext x; simp
  have h₂ : (fun i : Fin 2 => Polynomial.mapRingHom f (![X ^ 2 + 1, X] i)) =
      (![X ^ 2 + 1, X] : Fin 2 → S[X]) := by
    ext i
    fin_cases i <;> simp
  change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
  rw [h₁, h₂]

private lemma reciprocalLift_mul {R : Type*} [CommRing R] {p q : R[X]} {d e : ℕ}
    (hd : p.natDegree ≤ d) (he : q.natDegree ≤ e) :
    reciprocalLift (p * q) (d + e) = reciprocalLift p d * reciprocalLift q e := by
  simp [reciprocalLift, homogenize_mul p q hd he]

private lemma reciprocalLift_linear {R : Type*} [CommRing R] (x : R) :
    reciprocalLift (X - Polynomial.C x) 1 = X ^ 2 + 1 - Polynomial.C x * X := by
  simp [reciprocalLift, homogenize_X, homogenize_C]

private lemma reciprocalLift_eval {F : Type*} [Field F] {p : F[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) {z : F} (hz : z ≠ 0) :
    (reciprocalLift p d).eval z = p.eval (z + z⁻¹) * z ^ d := by
  have he : z ^ 2 + 1 = (z + z⁻¹) * z := by field_simp
  rw [reciprocalLift, ← coe_evalRingHom, MvPolynomial.map_aeval]
  have h₁ : (evalRingHom z).comp (algebraMap F F[X]) = RingHom.id F := by ext x; simp
  have h₂ : (fun i : Fin 2 => evalRingHom z (![X ^ 2 + 1, X] i)) = ![z ^ 2 + 1, z] := by
    ext i
    fin_cases i <;> simp
  rw [h₁, h₂]
  change MvPolynomial.eval (![z ^ 2 + 1, z]) _ = _
  rw [eval_homogenize hd (x := ![z ^ 2 + 1, z]) hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he, mul_div_cancel_right₀ _ hz]

private lemma reciprocalLift_monic_degree_aux (s : Multiset ℂ) :
    (reciprocalLift (s.map (fun x => X - Polynomial.C x)).prod s.card).Monic ∧
    (reciprocalLift (s.map (fun x => X - Polynomial.C x)).prod s.card).natDegree =
      2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalLift]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [add_comm, reciprocalLift_mul (by simp) (by
      rw [natDegree_multiset_prod_X_sub_C_eq_card])]
    have hbase : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      rw [← Polynomial.C_1, natDegree_X_pow_add_C]
    have hlin : (Polynomial.C x * X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    have hlt : (Polynomial.C x * X).natDegree < (X ^ 2 + 1 : ℂ[X]).natDegree :=
      by rw [hbase]; exact hlin.trans_lt (by decide)
    have hm : (X ^ 2 + 1 - Polynomial.C x * X : ℂ[X]).Monic := by
      refine Monic.sub_of_left (by simpa using monic_X_pow_add_C (1 : ℂ) two_ne_zero) ?_
      exact degree_lt_degree hlt
    have hd : (X ^ 2 + 1 - Polynomial.C x * X : ℂ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hbase]
    rw [reciprocalLift_linear]
    refine ⟨hm.mul ih.1, ?_⟩
    rw [natDegree_mul hm.ne_zero ih.1.ne_zero, hd, ih.2]
    omega

private lemma reciprocalLift_monic_degree {p : ℚ[X]} (hp : p.Monic) :
    (reciprocalLift p p.natDegree).Monic ∧
      (reciprocalLift p p.natDegree).natDegree = 2 * p.natDegree := by
  let q := p.map (algebraMap ℚ ℂ)
  have hsplit : q.Splits := IsAlgClosed.splits _
  have he := hsplit.eq_prod_roots_of_monic (hp.map (algebraMap ℚ ℂ))
  have hdeg : q.roots.card = p.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  have h := reciprocalLift_monic_degree_aux q.roots
  rw [← he, hdeg, ← reciprocalLift_map] at h
  exact ⟨monic_map_iff.mp h.1, (natDegree_map_eq_of_injective
    (algebraMap ℚ ℂ).injective _).symm.trans h.2⟩

private lemma reciprocalLift_derivative {p : ℂ[X]} {z : ℂ} (hz : z ≠ 0)
    (hp : p ≠ 0) (hroot : p.eval (z + z⁻¹) = 0) :
    (reciprocalLift p p.natDegree).derivative.eval z =
      (z - z⁻¹) * p.derivative.eval (z + z⁻¹) * z ^ (p.natDegree - 1) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hq₀ : q ≠ 0 := by rintro rfl; simp_all
  have hd : p.natDegree = 1 + q.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq₀, natDegree_X_sub_C]
  have hd' : p.natDegree - 1 = q.natDegree := by omega
  have h₁ : (X ^ 2 + 1 - Polynomial.C (z + z⁻¹) * X : ℂ[X]).eval z = 0 := by
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C]
    field_simp
    ring
  have h₂ : (X ^ 2 + 1 - Polynomial.C (z + z⁻¹) * X : ℂ[X]).derivative.eval z =
      z - z⁻¹ := by
    simp
    ring
  have h₃ : p.derivative.eval (z + z⁻¹) = q.eval (z + z⁻¹) := by
    rw [hq, derivative_mul]
    simp
  conv_lhs => rw [hd, hq, reciprocalLift_mul (natDegree_X_sub_C _).le le_rfl, reciprocalLift_linear]
  rw [derivative_mul, eval_add, eval_mul, eval_mul, h₁, zero_mul, add_zero, h₂,
    reciprocalLift_eval le_rfl hz, h₃, hd']
  ring

private lemma trace_not_gen {n : ℕ} (hn : 2 ≤ n) :
    let K := ℚ⟮zeta n⟯
    let z : K := AdjoinSimple.gen ℚ (zeta n)
    z ∉ ℚ⟮z + z⁻¹⟯ := by
  intro K z hz
  have hz' : zeta n ∈ ℚ⟮(zeta n) + (zeta n)⁻¹⟯ := by
    have hm : (ℚ⟮z + z⁻¹⟯ : IntermediateField ℚ K).map K.val =
        ℚ⟮(zeta n) + (zeta n)⁻¹⟯ := by
      erw [IntermediateField.adjoin_map, Set.image_singleton]
      congr 2
    rw [← hm]
    exact ⟨z, hz, rfl⟩
  rw [zeta_add_inv hn, IntermediateField.mem_adjoin_simple_iff] at hz'
  obtain ⟨f, g, he⟩ := hz'
  have he' : ∃ t : ℝ, zeta n = (t : ℂ) := by
    refine ⟨aeval (2 * Real.cos (Real.pi / n)) f /
      aeval (2 * Real.cos (Real.pi / n)) g, ?_⟩
    rw [he]
    change _ = (IsScalarTower.toAlgHom ℚ ℝ ℂ) (_ / _)
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
    rfl
  obtain ⟨t, ht⟩ := he'
  have hprim := zeta_primitive hn
  have hi := Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega))
  have heq : (zeta n)⁻¹ = zeta n := by rw [hi, ht, Complex.conj_ofReal]
  have hsq : zeta n ^ 2 = 1 := by
    calc
      zeta n ^ 2 = (zeta n)⁻¹ * zeta n := by rw [heq, pow_two]
      _ = 1 := inv_mul_cancel₀ (hprim.ne_zero (by omega))
  exact (by omega : ¬ 2 * n ≤ 2) (Nat.le_of_dvd (by decide) (hprim.dvd_of_pow_eq_one 2 hsq))

private lemma trace_minpoly {n : ℕ} (hn : 2 ≤ n) :
    let K := ℚ⟮zeta n⟯
    let z : K := AdjoinSimple.gen ℚ (zeta n)
    minpoly ℚ (z + z⁻¹) = C n := by
  intro K z
  erw [← minpoly.algHom_eq K.val K.val.injective (z + z⁻¹), map_add, map_inv₀]
  change minpoly ℚ (zeta n + (zeta n)⁻¹) = _
  rw [zeta_add_inv hn]
  exact minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (IsScalarTower.toAlgHom ℚ ℝ ℂ).injective (2 * Real.cos (Real.pi / n))

private lemma real_cyclotomic {n : ℕ} (hn : 2 ≤ n) :
    2 * δ n = (2 * n).totient ∧
      reciprocalLift (C n) (δ n) = cyclotomic (2 * n) ℚ := by
  let K := ℚ⟮zeta n⟯
  let z := AdjoinSimple.gen ℚ (zeta n)
  let E := ℚ⟮z + z⁻¹⟯
  have hprim := zeta_primitive hn
  let : NeZero (2 * n) := ⟨by omega⟩
  let : IsCyclotomicExtension {2 * n} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 * n) ℚ ℂ K hprim).mpr rfl
  let := IsCyclotomicExtension.finiteDimensional ({2 * n} : Set ℕ) ℚ K
  have hK : Module.finrank ℚ K = (2 * n).totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by omega))
  have hmin : minpoly ℚ (z + z⁻¹) = C n := trace_minpoly hn
  have hE : Module.finrank ℚ E = δ n := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), hmin]
    rfl
  have hrel : 2 ≤ Module.finrank E K := by
    have hpos : 0 < Module.finrank E K := Module.finrank_pos
    have hne : Module.finrank E K ≠ 1 := by
      intro he
      have htop := IntermediateField.finrank_eq_one_iff_eq_top.mp he
      apply trace_not_gen hn
      change z ∈ E
      rw [htop]
      exact IntermediateField.mem_top
    omega
  have hle : 2 * δ n ≤ (2 * n).totient := by
    rw [← hK, ← Module.finrank_mul_finrank ℚ E K, hE, mul_comm 2]
    exact Nat.mul_le_mul_left _ hrel
  have hlift := reciprocalLift_monic_degree (p := C n) (minpoly.monic (integral_trace hn))
  have hdvd : cyclotomic (2 * n) ℚ ∣ reciprocalLift (C n) (δ n) := by
    rw [cyclotomic_eq_minpoly_rat hprim (by omega)]
    apply minpoly.dvd
    rw [← eval_map_algebraMap, reciprocalLift_map, reciprocalLift_eval]
    · rw [zeta_add_inv hn, eval_map_algebraMap]
      change aeval (IsScalarTower.toAlgHom ℚ ℝ ℂ (2 * Real.cos (Real.pi / n))) (C n) * _ = 0
      rw [C, minpoly.aeval_algHom, zero_mul]
    · exact (natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _).le
    · exact hprim.ne_zero (by omega)
  have hd := natDegree_le_of_dvd hdvd hlift.1.ne_zero
  have hdeg : (reciprocalLift (C n) (δ n)).natDegree = 2 * δ n := hlift.2
  rw [natDegree_cyclotomic, hdeg] at hd
  refine ⟨le_antisymm hle hd, ?_⟩
  change reciprocalLift (C n) (C n).natDegree = cyclotomic (2 * n) ℚ
  refine eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ _) hlift.1 hdvd ?_
  change (reciprocalLift (C n) (δ n)).natDegree ≤ _
  rw [hdeg, natDegree_cyclotomic]
  exact hle

private lemma norm_cyclotomic_derivative {m : ℕ} (hm : 2 < m)
    {K : Type*} [Field K] [CharZero K] [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] {z : K} (hz : IsPrimitiveRoot z m) :
    Algebra.norm ℚ (aeval z (cyclotomic m ℚ).derivative) =
      (m : ℚ) ^ m.totient / ∏ p ∈ m.primeFactors, (p : ℚ) ^ (m.totient / (p - 1)) := by
  let : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  let b := hz.powerBasis ℚ
  let bi := hz.integralPowerBasis
  have hdim : bi.dim = b.dim := by
    dsimp only [bi]
    rw [IsPrimitiveRoot.integralPowerBasis_dim, ← PowerBasis.finrank]
    exact (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by omega))).symm
  have hbasis : (bi.basis.localizationLocalization ℚ ℤ⁰ K).reindex (finCongr hdim) =
      b.basis := by
    ext i
    rw [Module.Basis.reindex_apply, Module.Basis.localizationLocalization_apply,
      PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, map_pow]
    congr 1
    dsimp only [bi, b]
    rw [IsPrimitiveRoot.integralPowerBasis_gen, IsPrimitiveRoot.powerBasis_gen]
    rfl
  have hD : (NumberField.discr K : ℚ) = Algebra.discr ℚ b.basis := by
    rw [← NumberField.discr_eq_discr K bi.basis]
    change algebraMap ℤ ℚ _ = _
    rw [← Algebra.discr_localizationLocalization ℤ ℤ⁰ K, ← Algebra.discr_reindex _ _
      (finCongr hdim)]
    apply congrArg (Algebra.discr ℚ)
    funext i
    simpa only [Function.comp_apply, Module.Basis.reindex_apply] using
      congrArg (fun B : Module.Basis (Fin b.dim) ℚ K => B i) hbasis
  have h := Algebra.discr_powerBasis_eq_norm ℚ b
  have hgen : b.gen = z := hz.powerBasis_gen ℚ
  rw [← hD, hgen, ← cyclotomic_eq_minpoly_rat hz (by omega),
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by omega : 0 < m)),
    IsCyclotomicExtension.Rat.discr m K] at h
  have hdvd : (↑(∏ p ∈ m.primeFactors, p ^ (m.totient / (p - 1))) : ℤ) ∣
      (m : ℤ) ^ m.totient := by
    exact_mod_cast Nat.prod_primeFactors_pow_totient_ediv_dvd (by omega : 0 < m)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_div_charZero hdvd,
    Int.cast_pow, Int.cast_natCast, Int.cast_natCast, Nat.cast_prod] at h
  simp only [Nat.cast_pow] at h
  have heven := Nat.totient_even hm
  have hodd : Odd (m.totient - 1) := by
    have hpos := Nat.totient_pos.mpr (by omega : 0 < m)
    rw [Nat.even_iff] at heven
    rw [Nat.odd_iff]
    omega
  have hsign : m.totient * (m.totient - 1) / 2 =
      m.totient / 2 * (m.totient - 1) := by
    rw [mul_comm m.totient, Nat.mul_div_assoc _ heven.two_dvd, mul_comm]
  rw [hsign, mul_comm (m.totient / 2) (m.totient - 1), pow_mul, hodd.neg_one_pow] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (show (-1 : ℚ) ≠ 0 by norm_num)) h).symm

private lemma norm_zeta_sq_sub_one {n : ℕ} (hn : 2 < n)
    {K : Type*} [Field K] [CharZero K] [NeZero (2 * n)]
    [IsCyclotomicExtension {2 * n} ℚ K] {z : K} (hz : IsPrimitiveRoot z (2 * n)) :
    Algebra.norm ℚ (z ^ 2 - 1) =
      (((cyclotomic n ℤ).eval 1 : ℤ) : ℚ) ^ (if Even n then 2 else 1) := by
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {2 * n} ℚ K
  let F := ℚ⟮z ^ 2⟯
  let w : F := AdjoinSimple.gen ℚ (z ^ 2)
  let : NeZero n := ⟨by omega⟩
  have hw₀ : IsPrimitiveRoot (z ^ 2) n := hz.pow (by omega) rfl
  have hw : IsPrimitiveRoot w n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hw₀
  let : IsCyclotomicExtension {n} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ K F hw₀).mpr rfl
  have hF : Module.finrank ℚ F = n.totient :=
    IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat (by omega : 0 < n))
  have hK : Module.finrank ℚ K = (2 * n).totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by omega))
  have hrel : Module.finrank F K = if Even n then 2 else 1 := by
    have ht := Module.finrank_mul_finrank ℚ F K
    rw [hF, hK] at ht
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by omega : 0 < n))
    rw [ht]
    by_cases he : Even n
    · rw [if_pos he, Nat.totient_two_mul_of_even he, mul_comm]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      simp [he, Nat.totient_two_mul_of_odd ho]
  have hcoe : algebraMap F K (w - 1) = z ^ 2 - 1 := by
    rw [map_sub, map_one]
    rfl
  rw [← hcoe, ← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow, hrel,
    hw.sub_one_norm_eq_eval_cyclotomic hn (cyclotomic.irreducible_rat (by omega))]

private noncomputable def oddPrimeProduct (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors.filter (· ≠ 2), (p : ℂ) ^ (2 * δ n / (p - 1))

private lemma two_mul_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    (2 * n).primeFactors = insert 2 (n.primeFactors.filter (· ≠ 2)) := by
  ext p
  rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by omega), Nat.prime_two.primeFactors]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
  by_cases h : p = 2 <;> simp [h]

private lemma trace_derivative {n : ℕ} (hn : 2 ≤ n) :
    let K := ℚ⟮zeta n⟯
    let z : K := AdjoinSimple.gen ℚ (zeta n)
    aeval z (cyclotomic (2 * n) ℚ).derivative =
      z⁻¹ * (z ^ 2 - 1) * aeval (z + z⁻¹) (C n).derivative * z ^ (δ n - 1) := by
  intro K z
  have hz := (zeta_primitive hn).ne_zero (by omega)
  apply K.val.injective
  change K.val _ = K.val _
  rw [map_mul K.val, map_mul K.val, map_mul K.val, map_pow K.val, map_sub K.val,
    map_one K.val, map_pow K.val, map_inv₀ K.val, ← aeval_algHom_apply,
    ← aeval_algHom_apply, map_add K.val, map_inv₀ K.val]
  change aeval (zeta n) (cyclotomic (2 * n) ℚ).derivative =
    (zeta n)⁻¹ * ((zeta n) ^ 2 - 1) * aeval (zeta n + (zeta n)⁻¹) (C n).derivative *
      zeta n ^ (δ n - 1)
  let f := algebraMap ℚ ℂ
  have hm : (C n).Monic := minpoly.monic (integral_trace hn)
  have hd : ((C n).map f).natDegree = δ n :=
    natDegree_map_eq_of_injective f.injective _
  have hroot : ((C n).map f).eval (zeta n + (zeta n)⁻¹) = 0 := by
    rw [eval_map_algebraMap, zeta_add_inv hn]
    exact minpoly.aeval_algHom ℚ (IsScalarTower.toAlgHom ℚ ℝ ℂ) _
  have H := reciprocalLift_derivative hz (hm.map f).ne_zero hroot
  rw [hd, ← reciprocalLift_map, (real_cyclotomic hn).2, derivative_map,
    eval_map_algebraMap, derivative_map, eval_map_algebraMap] at H
  rw [H]
  have hz' : zeta n - (zeta n)⁻¹ = (zeta n)⁻¹ * ((zeta n)^2 - 1) := by field_simp
  rw [hz']

/-- The factor from the quadratic extension is the norm of `ζ² - 1`. -/
private lemma a_sq {n : ℕ} (hn : 2 < n) :
    a n ^ 2 = (((cyclotomic n ℤ).eval 1 : ℤ) : ℂ) ^ (if Even n then 2 else 1) *
      oddPrimeProduct n := by
  classical
  let K := ℚ⟮zeta n⟯
  let z : K := AdjoinSimple.gen ℚ (zeta n)
  let E := ℚ⟮z + z⁻¹⟯
  let x : E := AdjoinSimple.gen ℚ (z + z⁻¹)
  have hprim := zeta_primitive (by omega : 2 ≤ n)
  let : NeZero (2 * n) := ⟨by omega⟩
  let : IsCyclotomicExtension {2 * n} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 * n) ℚ ℂ K hprim).mpr rfl
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {2 * n} ℚ K
  have hz : IsPrimitiveRoot z (2 * n) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hprim
  have hx : IsIntegral ℚ (z + z⁻¹) := Algebra.IsIntegral.isIntegral _
  let b := IntermediateField.adjoin.powerBasis hx
  have hb : b.gen = x := IntermediateField.adjoin.powerBasis_gen hx
  have hmin : minpoly ℚ b.gen = C n := by
    erw [hb, IntermediateField.minpoly_gen]
    exact trace_minpoly (by omega)
  have hd := (real_cyclotomic (by omega : 2 ≤ n)).1
  have hrel : Module.finrank E K = 2 := by
    have hE : Module.finrank ℚ E = δ n := by
      erw [b.finrank, ← PowerBasis.natDegree_minpoly, hmin]
      rfl
    have hK := IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by omega : 0 < 2 * n))
    have ht := Module.finrank_mul_finrank ℚ E K
    rw [hE, hK, ← hd, mul_comm 2] at ht
    exact Nat.eq_of_mul_eq_mul_left (minpoly.natDegree_pos (integral_trace (by omega))) ht
  have hN := congrArg (Algebra.norm ℚ) (trace_derivative (by omega : 2 ≤ n))
  have hnz : Algebra.norm ℚ z = 1 := hz.norm_eq_one (by omega)
    (cyclotomic.irreducible_rat (by omega))
  have heval : aeval (z + z⁻¹) (C n).derivative =
      algebraMap E K (aeval x (C n).derivative) := by
    exact aeval_algHom_apply E.val x _
  rw [norm_cyclotomic_derivative (by omega) hz, map_mul, map_mul, map_mul, map_pow,
    Algebra.norm_inv, hnz, inv_one, one_mul, one_pow, mul_one,
    norm_zeta_sq_sub_one hn hz, heval, ← Algebra.norm_norm (S := E),
    Algebra.norm_algebraMap, map_pow, hrel] at hN
  have hDiscr := Algebra.discr_powerBasis_eq_norm ℚ b
  erw [hmin, hb] at hDiscr
  have hsq := congrArg (fun t : ℚ => t ^ 2) hDiscr
  simp only [mul_pow, ← pow_mul] at hsq
  rw [(even_two.mul_left _).neg_one_pow, one_mul] at hsq
  erw [← hsq] at hN
  have hC := congrArg (algebraMap ℚ ℂ) hN
  simp only [map_div₀, map_pow, map_mul, map_prod, map_natCast, map_intCast,
    disc_powerBasis b hmin] at hC
  rw [← hd, two_mul_primeFactors (by omega), Finset.prod_insert (by simp),
    show (2 : ℕ) - 1 = 1 by decide, Nat.div_one, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hC
  change (2 : ℂ) ^ (2 * δ n) * (n : ℂ) ^ (2 * δ n) /
    (2 ^ (2 * δ n) * oddPrimeProduct n) = _ at hC
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))] at hC
  have hp : oddPrimeProduct n ≠ 0 := by
    unfold oddPrimeProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hD : disc n ≠ 0 := by
    rw [← disc_powerBasis b hmin]
    simpa using (algebraMap ℚ ℂ).injective.ne (Algebra.discr_not_zero_of_basis ℚ b.basis)
  rw [a, div_pow, ← pow_mul, mul_comm (δ n), div_eq_iff (pow_ne_zero _ hD)]
  rw [div_eq_iff hp] at hC
  calc
    (n : ℂ) ^ (2 * δ n) = _ := hC
    _ = _ := by ring

private lemma every_root_real {n : ℕ} (hn : 2 ≤ n) {t : ℂ} (ht : t ∈ (C n).aroots ℂ) :
    ((t.re : ℝ) : ℂ) = t := by
  let q : ℂ[X] := X ^ 2 + 1 - Polynomial.C t * X
  have hbase : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, natDegree_X_pow_add_C]
  have hlin : (Polynomial.C t * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hqdeg : q.natDegree = 2 := by
    have hh : (Polynomial.C t * X).natDegree < (X ^ 2 + 1 : ℂ[X]).natDegree := by omega
    exact (natDegree_sub_eq_left_of_natDegree_lt hh).trans hbase
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (by
    intro he
    have h := congrArg (fun d : WithBot ℕ => d.unbotD 0) he
    rw [degree_eq_natDegree (by intro h; simp [h] at hqdeg)] at h
    simp [hqdeg] at h)
  have hz' : z ≠ 0 := by rintro rfl; simp [IsRoot.def, q] at hz
  have hrel : z + z⁻¹ = t := by
    have he : z ^ 2 + 1 = t * z := sub_eq_zero.mp (by simpa [IsRoot.def, q] using hz)
    apply mul_right_cancel₀ hz'
    rw [add_mul, inv_mul_cancel₀ hz', ← pow_two, he]
  have hd : ((C n).map (algebraMap ℚ ℂ)).natDegree ≤ δ n :=
    (natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective (C n)).le
  have hr : (cyclotomic (2 * n) ℂ).IsRoot z := by
    rw [← map_cyclotomic (2 * n) (algebraMap ℚ ℂ), ← (real_cyclotomic hn).2, reciprocalLift_map,
      IsRoot.def, reciprocalLift_eval hd hz', hrel, eval_map_algebraMap,
      (mem_aroots.mp ht).2, zero_mul]
  have hprim := (isRoot_cyclotomic_iff_charZero (by omega : 0 < 2 * n)).mp hr
  rw [← hrel, Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega)), Complex.add_conj]
  simp

private lemma a_nonnegative_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℝ, 0 ≤ x ∧ a n = (x : ℂ) := by
  let s := (C n).aroots ℂ
  have hs : s.toList.length = δ n := root_list_length n
  have hr (i : Fin (δ n)) : (((r n i).re : ℝ) : ℂ) = r n i := by
    apply every_root_real hn
    change s.toList.getD (finCongr hs.symm i) 0 ∈ s
    rw [List.getD_eq_get s.toList 0 (finCongr hs.symm i), ← Multiset.mem_toList]
    exact List.get_mem _ _
  let M := Matrix.vandermonde (fun i : Fin (δ n) => (r n i).re)
  have hM : Complex.ofRealHom.mapMatrix M = Matrix.vandermonde (r n) := by
    ext i j
    change (((r n i).re ^ (j : ℕ) : ℝ) : ℂ) = r n i ^ (j : ℕ)
    rw [Complex.ofReal_pow, hr]
  refine ⟨(n : ℝ) ^ δ n / M.det ^ 2, by positivity, ?_⟩
  rw [a, disc, ← hM, ← RingHom.map_det]
  push_cast
  rfl

private lemma a_eq_of_sq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (h : a n ^ 2 = (x : ℂ) ^ 2) : a n = (x : ℂ) := by
  obtain ⟨y, hy, he⟩ := a_nonnegative_real hn
  rw [he] at h ⊢
  have hh : y ^ 2 = x ^ 2 := by exact_mod_cast h
  have hxy : y = x := by
    have hh' : (y - x) * (y + x) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh' with h | h <;> linarith
  rw [hxy]

private lemma a_two : a 2 = 2 := by
  have hC : C 2 = X := by
    simp [C, Real.cos_pi_div_two]
  have hd : δ 2 = 1 := by simp [δ, hC]
  have hD : disc 2 = 1 := by
    rw [disc, ← Matrix.det_reindex_self (finCongr hd), Matrix.det_fin_one]
    simp [Matrix.vandermonde_apply, Matrix.reindex_apply]
  simp [a, hd, hD]

private lemma a_two_pow {k : ℕ} (hk : 1 ≤ k) : a (2 ^ k) = 2 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simpa using a_two
    | succ k =>
      have h2 : 2 < (2 : ℕ) ^ (k + 1 + 1) := by
        rw [pow_succ, pow_succ]
        have := Nat.one_le_pow k 2 (by decide)
        omega
      have he : Even ((2 : ℕ) ^ (k + 1 + 1)) := by rw [pow_succ]; exact even_two.mul_left _
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      change a (2 ^ (k + 1 + 1)) = 2
      apply a_eq_of_sq (by omega) (x := 2) (by norm_num)
      rw [a_sq h2, if_pos he, eval_one_cyclotomic_prime_pow, oddPrimeProduct,
        Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
      simp [Finset.filter_singleton]

private lemma a_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    a (p ^ k) = ((p ^ ((p ^ (k - 1) + 1) / 2) : ℕ) : ℂ) := by
  have hodd := hp.odd_of_ne_two hp2
  have hodd' : Odd (p ^ k) := hodd.pow
  have hn : 2 < p ^ k := lt_of_lt_of_le (by have := hp.two_le; omega)
    (Nat.le_self_pow (by omega) _)
  have hz := (real_cyclotomic (by omega : 2 ≤ p ^ k)).1
  rw [Nat.totient_two_mul_of_odd hodd', Nat.totient_prime_pow hp (by omega)] at hz
  have he : 2 ∣ p ^ (k - 1) + 1 := ((hodd.pow : Odd (p ^ (k - 1))).add_odd odd_one).two_dvd
  have hexp : 2 * δ (p ^ k) / (p - 1) = p ^ (k - 1) := by
    rw [hz, Nat.mul_div_cancel _ (by have := hp.two_le; omega)]
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at he hexp
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  apply a_eq_of_sq (by omega) (by positivity)
  push_cast
  rw [a_sq hn, if_neg (Nat.not_even_iff_odd.mpr hodd'), eval_one_cyclotomic_prime_pow,
    oddPrimeProduct, Nat.primeFactors_prime_pow (by omega) hp,
    Finset.filter_singleton, if_pos hp2, Finset.prod_singleton, hexp, pow_one,
    Int.cast_natCast, ← pow_mul, Nat.div_mul_cancel he, pow_succ, mul_comm]

private lemma sub_one_dvd_degree {n p : ℕ} (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n)
    (hp : p ∈ n.primeFactors.filter (· ≠ 2)) : p - 1 ∣ δ n := by
  obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpm
  have hpdvd := Nat.dvd_of_mem_primeFactors hpm
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [(real_cyclotomic hn).1]
  by_cases he : Even n
  · have hco := (Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm
    have h2p : 2 * p ∣ n := hco.mul_dvd_of_dvd_of_dvd he.two_dvd hpdvd
    have h4p : 4 * p ∣ 2 * n := by simpa [← mul_assoc] using Nat.mul_dvd_mul_left 2 h2p
    have h4co : Nat.Coprime 4 p := by
      simpa using hco.pow_left 2
    convert Nat.totient_dvd_of_dvd h4p using 1
    have h4 : Nat.totient 4 = 2 := by decide
    rw [Nat.totient_mul h4co, Nat.totient_prime hprime, h4]
  · obtain ⟨q, hqm, hqp⟩ := ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hnp).exists_ne p
    have hqprime := Nat.prime_of_mem_primeFactors hqm
    have hqdvd := Nat.dvd_of_mem_primeFactors hqm
    have hq2 : q ≠ 2 := by
      intro heq
      subst q
      exact he (even_iff_two_dvd.mpr hqdvd)
    have hco := (Nat.coprime_primes hprime hqprime).mpr hqp.symm
    have hpq : p * q ∣ n := hco.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
    have htot := Nat.totient_dvd_of_dvd (hpq.trans (dvd_mul_left n 2))
    rw [Nat.totient_mul hco, Nat.totient_prime hprime, Nat.totient_prime hqprime] at htot
    exact (mul_comm 2 (p - 1) ▸
      Nat.mul_dvd_mul_left (p - 1) (hqprime.even_sub_one hq2).two_dvd).trans htot

private lemma a_not_prime_pow {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n) :
    a n = (((n.primeFactors.filter (· ≠ 2)).prod
      (fun p => p ^ (δ n / (p - 1))) : ℕ) : ℂ) := by
  have hn' : 2 < n := by
    have hne : n ≠ 2 := by rintro rfl; exact hnp Nat.prime_two.isPrimePow
    omega
  let B : ℕ := ∏ p ∈ n.primeFactors.filter (· ≠ 2), p ^ (δ n / (p - 1))
  change a n = (B : ℂ)
  apply a_eq_of_sq hn (x := (B : ℝ)) (by positivity)
  push_cast
  have hEval : (cyclotomic n ℤ).eval 1 = 1 := by
    apply eval_one_cyclotomic_not_prime_pow
    intro p hp k he
    exact hnp ((isPrimePow_nat_iff n).mpr ⟨p, k, hp, by
      by_contra! hk
      simp [show k = 0 by omega] at he
      omega, he⟩)
  rw [a_sq hn', hEval, Int.cast_one, one_pow, one_mul, oddPrimeProduct]
  dsimp [B]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.mul_div_assoc _ (sub_one_dvd_degree hn hnp hp), mul_comm 2, pow_mul]

end OMA.S_oeis_a215041

theorem OMA.solution : type_of% @OMA.S_oeis_a215041.main :=
  ⟨fun _ => S_oeis_a215041.a_two_pow, fun _ _ => S_oeis_a215041.a_odd_prime_pow,
    fun _ => S_oeis_a215041.a_not_prime_pow⟩
