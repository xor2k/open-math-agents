import OMAStatements.S_mo_327967
open OMA.S_mo_327967

lemma oma_integral_stable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (M : Submodule R F) (hM : M.FG) (h1 : (1 : F) ∈ M) (z : F)
    (hz : ∀ y ∈ M, z * y ∈ M) : IsIntegral R z := by
  let : Module.Finite R M := Module.Finite.of_fg hM
  let f : Module.End R M :=
    { toFun := fun y => ⟨z * y, hz y y.property⟩
      map_add' := fun a b => Subtype.ext (mul_add z a b)
      map_smul' := fun r a => Subtype.ext (mul_smul_comm r z (a : F)) }
  have hf : IsIntegral R f := Algebra.IsIntegral.isIntegral f
  obtain ⟨p, hp, hpz⟩ := hf
  have pow_apply (n : ℕ) (y : M) : (((f ^ n) y : M) : F) = z ^ n * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      change z * (↑((f ^ n) y) : F) = _
      rw [ih, mul_assoc]
  have eval_apply (q : Polynomial R) (y : M) :
      (((Polynomial.aeval f q) y : M) : F) = Polynomial.aeval z q * y := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb, add_mul]
    | monomial n r =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, LinearMap.smul_apply, Submodule.coe_smul, pow_apply]
  refine ⟨p, hp, ?_⟩
  have he := eval_apply p ⟨1, h1⟩
  change Polynomial.aeval f p = 0 at hpz
  change Polynomial.aeval z p = 0
  simpa [hpz] using he.symm

lemma oma_integral_laurent {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (x z : F) (hx : x ≠ 0)
    (ha : z ∈ Algebra.adjoin R ({x} : Set F))
    (hb : z ∈ Algebra.adjoin R ({x⁻¹} : Set F)) : IsIntegral R z := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha hb
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  change Polynomial.aeval x p = z at hp
  change Polynomial.aeval x⁻¹ q = z at hq
  let N : ℤ := (max p.natDegree q.natDegree : ℕ)
  let s := (Finset.Icc (-N) N).image (fun i : ℤ => x ^ i)
  let M := Submodule.span R (s : Set F)
  have hN : 0 ≤ N := Int.natCast_nonneg _
  have memM (i : ℤ) (hi : -N ≤ i) (hi' : i ≤ N) : x ^ i ∈ M :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hi'⟩, rfl⟩)
  apply oma_integral_stable M ⟨s, rfl⟩ (by simpa using memM 0 (by omega) hN) z
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    by_cases h : i ≤ 0
    · rw [← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      apply M.sum_mem
      intro j hj
      have hj' : (j : ℤ) ≤ N := by
        dsimp only [N]
        exact_mod_cast (Polynomial.le_natDegree_of_mem_supp j hj).trans
          (le_max_left p.natDegree q.natDegree)
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hx]
      rw [← Algebra.smul_def]
      exact M.smul_mem (p.coeff j) (memM ((j : ℤ) + i) (by omega) (by omega))
    · rw [← hq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      apply M.sum_mem
      intro j hj
      have hj' : (j : ℤ) ≤ N := by
        dsimp only [N]
        exact_mod_cast (Polynomial.le_natDegree_of_mem_supp j hj).trans
          (le_max_right p.natDegree q.natDegree)
      rw [mul_assoc, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ hx, ← Algebra.smul_def]
      exact M.smul_mem (q.coeff j) (memM (-(j : ℤ) + i) (by omega) (by omega))
  | zero => simp
  | add a b ha hb ia ib => simpa only [mul_add] using M.add_mem ia ib
  | smul r a ha ia => simpa only [mul_smul_comm] using M.smul_mem r ia

lemma oma_adjoin_zpow {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (x : F) (e : ℤ) (he : 0 ≤ e) :
    x ^ e ∈ Algebra.adjoin R ({x} : Set F) := by
  lift e to ℕ using he
  rw [zpow_natCast]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) _

lemma oma_split {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    (R : ValuationSubring K) (x : F) (hx : x ≠ 0) :
    ∃ u v : F, u + v = -1 ∧ IsIntegral R u ∧ IsIntegral R v ∧
      IsIntegral R (u * x⁻¹) ∧ IsIntegral R (v * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hpne : p.support.Nonempty := by
    by_contra he
    exact hp (Polynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he))
  obtain ⟨k, hk, hmax⟩ := p.support.exists_max_image (fun i => R.valuation (p.coeff i)) hpne
  have hk0 : p.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  let a (i : ℕ) : R := ⟨p.coeff i / p.coeff k, by
    by_cases hi : i ∈ p.support
    · rw [← R.valuation_le_one_iff, map_div₀, div_le_one₀]
      · exact hmax i hi
      · exact pos_iff_ne_zero.mpr ((map_ne_zero R.valuation).mpr hk0)
    · rw [Polynomial.notMem_support_iff.mp hi, zero_div]
      exact R.toSubring.zero_mem⟩
  let f (i : ℕ) : F := algebraMap R F (a i) * x ^ ((i : ℤ) - k)
  have f_eq (i : ℕ) :
      f i = (algebraMap K F (p.coeff k))⁻¹ * x ^ (-(k : ℤ)) *
        (algebraMap K F (p.coeff i) * x ^ i) := by
    change algebraMap K F (p.coeff i / p.coeff k) * x ^ ((i : ℤ) - k) = _
    rw [map_div₀, sub_eq_add_neg, zpow_add₀ hx, zpow_natCast, div_eq_mul_inv]
    ac_rfl
  have f_k : f k = 1 := by
    change algebraMap K F (p.coeff k / p.coeff k) * x ^ ((k : ℤ) - k) = 1
    rw [div_self hk0, map_one, sub_self, zpow_zero, one_mul]
  have sum_f : ∑ i ∈ p.support, f i = 0 := by
    change Polynomial.aeval x p = 0 at hpx
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpx
    simp only [f_eq, ← Finset.mul_sum, hpx, mul_zero]
  let hi := (p.support.erase k).filter (fun i => k < i)
  let lo := (p.support.erase k).filter (fun i => ¬ k < i)
  let u := ∑ i ∈ hi, f i
  let v := ∑ i ∈ lo, f i
  have huv : u + v = -1 := by
    have H := Finset.sum_erase_add p.support f hk
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun i => k < i), f_k, sum_f] at H
    change u + v + 1 = 0 at H
    exact eq_neg_of_add_eq_zero_left H
  let A := Algebra.adjoin R ({x} : Set F)
  let B := Algebra.adjoin R ({x⁻¹} : Set F)
  have hU (d : ℤ) (hd : -1 ≤ d) : u * x ^ d ∈ A := by
    dsimp only [u]
    rw [Finset.sum_mul]
    apply A.sum_mem
    intro i hm
    have hki : k < i := (Finset.mem_filter.mp hm).2
    rw [show f i = algebraMap R F (a i) * x ^ ((i : ℤ) - k) from rfl,
      mul_assoc, ← zpow_add₀ hx]
    exact A.mul_mem (A.algebraMap_mem _) (oma_adjoin_zpow x _ (by omega))
  have hV (d : ℤ) (hd : d ≤ 1) : v * x ^ d ∈ B := by
    dsimp only [v]
    rw [Finset.sum_mul]
    apply B.sum_mem
    intro i hm
    obtain ⟨he, hki⟩ := Finset.mem_filter.mp hm
    have hik : i ≠ k := (Finset.mem_erase.mp he).1
    rw [show f i = algebraMap R F (a i) * x ^ ((i : ℤ) - k) from rfl,
      mul_assoc, ← zpow_add₀ hx]
    apply B.mul_mem (B.algebraMap_mem _)
    rw [show (i : ℤ) - k + d = -(-((i : ℤ) - k + d)) by omega, zpow_neg,
      ← inv_zpow]
    exact oma_adjoin_zpow x⁻¹ _ (by omega)
  have u_A : u ∈ A := by simpa using hU 0 (by decide)
  have v_B : v ∈ B := by simpa using hV 0 (by decide)
  have u_B : u ∈ B := by
    have e : u = -1 - v := by linear_combination huv
    rw [e]
    exact B.sub_mem (B.neg_mem B.one_mem) v_B
  have v_A : v ∈ A := by
    have e : v = -1 - u := by linear_combination huv
    rw [e]
    exact A.sub_mem (A.neg_mem A.one_mem) u_A
  have ux_A : u * x⁻¹ ∈ A := by simpa using hU (-1) (by decide)
  have vx_B : v * x ∈ B := by simpa using hV 1 (by decide)
  have x_A : x ∈ A := Algebra.subset_adjoin (Set.mem_singleton x)
  have xi_B : x⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_singleton x⁻¹)
  exact ⟨u, v, huv, oma_integral_laurent x u hx u_A u_B,
    oma_integral_laurent x v hx v_A v_B,
    oma_integral_laurent x (u * x⁻¹) hx ux_A (B.mul_mem u_B xi_B),
    oma_integral_laurent x (v * x) hx (A.mul_mem v_A x_A) vx_B⟩

lemma oma_mem_local {F : Type*} [Field F] (S : Subring F) (m : Ideal S) [m.IsPrime]
    (x : F) (a b : S) (hb : b ∉ m) (h : x * (b : F) = a) :
    x ∈ (LocalSubring.ofPrime S m).toSubring := by
  let T := (LocalSubring.ofPrime S m).toSubring
  obtain ⟨u, hu⟩ := IsLocalization.map_units T (⟨b, hb⟩ : m.primeCompl)
  have he : x * ((u : T) : F) = (a : F) := by
    rw [hu]
    exact h
  have inv_mem : ((↑(u⁻¹) : T) : F) ∈ T := (↑(u⁻¹) : T).property
  have ha : (a : F) ∈ T := (algebraMap S T a).property
  have hv : ((↑u : T) : F) * ((↑(u⁻¹) : T) : F) = 1 :=
    congrArg (fun t : T => (t : F)) (Units.mul_inv u)
  have eqx : (a : F) * ((↑(u⁻¹) : T) : F) = x := by rw [← he, mul_assoc, hv, mul_one]
  rw [← eqx]
  exact T.mul_mem ha inv_mem

lemma oma_local_equiv {F : Type*} [Field F] (S : Subring F) (m : Ideal S) [m.IsPrime] :
    Nonempty ((LocalSubring.ofPrime S m).toSubring ≃+* Localization.AtPrime m) :=
  ⟨(IsLocalization.algEquiv m.primeCompl (LocalSubring.ofPrime S m).toSubring
    (Localization.AtPrime m)).toRingEquiv⟩

theorem OMA.solution : type_of% @OMA.S_mo_327967.main := by
  intro K L _ _ _ _ R m _
  classical
  let S := (integralClosure R L).toSubring
  let T := (LocalSubring.ofPrime S m).toSubring
  let V : ValuationSubring L :=
    { toSubring := T
      mem_or_inv_mem' := by
        intro x
        by_cases hx : x = 0
        · exact Or.inl (hx.symm ▸ T.zero_mem)
        obtain ⟨u, v, huv, hu, hv, hux, hvx⟩ := oma_split R x hx
        let a : S := ⟨u, hu⟩
        let b : S := ⟨v, hv⟩
        by_cases hb : b ∈ m
        · have ha : a ∉ m := by
            intro ham
            have hc := m.add_mem ham hb
            have hab : a + b = -1 := Subtype.ext huv
            rw [hab] at hc
            have h1 : (1 : S) ∈ m := by simpa using m.neg_mem hc
            exact ‹m.IsMaximal›.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
          exact Or.inr (oma_mem_local S m x⁻¹ ⟨u * x⁻¹, hux⟩ a ha (mul_comm _ _))
        · exact Or.inl (oma_mem_local S m x ⟨v * x, hvx⟩ b hb (mul_comm _ _)) }
  refine ⟨?_, ⟨V, rfl⟩⟩
  obtain ⟨e⟩ := oma_local_equiv S m
  change V ≃+* Localization.AtPrime m at e
  refine @ValuationRing.mk _ _ _ ⟨?_⟩
  intro x y
  rcases ValuationRing.dvd_total (e.symm x) (e.symm y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨e c, Or.inl (by simpa using (congrArg e hc).symm)⟩
  · exact ⟨e c, Or.inr (by simpa using (congrArg e hc).symm)⟩
