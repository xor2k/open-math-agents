import OMAStatements.S_mo_415101

/-!
# Proof: the cone over the Fermat cubic is Cohen-Macaulay, chain connected, not rationally connected

Source: https://mathoverflow.net/questions/415101
Credit: @Kay0k1
-/

open Polynomial

private lemma natDegree_triple {k : Type} [Field k] (h3 : (3 : k) ≠ 0) (a b c : Polynomial k)
    (hab : IsCoprime a b) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have cop : ∀ x y z : Polynomial k, IsCoprime x y → x ^ 3 + y ^ 3 + z ^ 3 = 0 → IsCoprime x z := by
    intro x y z hxy hx
    have h1 : IsCoprime (x ^ 3) (y ^ 3) := hxy.pow
    have hz : z ^ 3 = -(y ^ 3) + x ^ 3 * (-1) := by linear_combination hx
    have h2 : IsCoprime (x ^ 3) (z ^ 3) := by
      rw [hz]
      exact h1.neg_right.add_mul_left_right (-1)
    exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 h2
  have hac : IsCoprime a c := cop a b c hab h
  have hbc : IsCoprime b c := cop b a c hab.symm (by linear_combination h)
  have zero_case : ∀ y z : Polynomial k, IsCoprime 0 y → y ^ 3 + z ^ 3 = 0 →
      y.natDegree = 0 ∧ z.natDegree = 0 := by
    intro y z hy hyz
    have hu : IsUnit y := isCoprime_zero_left.1 hy
    have hz : IsUnit (z ^ 3) := by
      have : z ^ 3 = -(y ^ 3) := by linear_combination hyz
      rw [this]
      exact (hu.pow 3).neg
    exact ⟨natDegree_eq_zero_of_isUnit hu,
      natDegree_eq_zero_of_isUnit ((isUnit_pow_iff (by norm_num)).1 hz)⟩
  by_cases ha : a = 0
  · subst ha
    have := zero_case b c hab (by linear_combination h)
    exact ⟨natDegree_zero, this.1, this.2⟩
  by_cases hb : b = 0
  · subst hb
    have := zero_case a c hab.symm (by linear_combination h)
    exact ⟨this.1, natDegree_zero, this.2⟩
  by_cases hc : c = 0
  · subst hc
    have := zero_case a b hac.symm (by linear_combination h)
    exact ⟨this.1, this.2, natDegree_zero⟩
  have h3' : ((3 : ℕ) : k) ≠ 0 := by exact_mod_cast h3
  have := Polynomial.flt (n := 3) le_rfl h3' ha hb (neg_ne_zero.2 hc) hab
    (by linear_combination h)
  simpa using this

private lemma curve_on_ruling {k : Type} [Field k] (h3 : (3 : k) ≠ 0) (a b c : Polynomial k)
    (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    ∃ (g : Polynomial k) (u v w : k), a = C u * g ∧ b = C v * g ∧ c = C w * g := by
  classical
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨ha, hb⟩ := hab
    subst ha hb
    have hc : c = 0 := by
      have : c ^ 3 = 0 := by linear_combination h
      exact eq_zero_of_pow_eq_zero this
    exact ⟨0, 0, 0, 0, by simp, by simp, by simp [hc]⟩
  have hg : gcd a b ≠ 0 := fun h0 => hab ((gcd_eq_zero_iff a b).1 h0)
  obtain ⟨a', b', ha', hb', hu⟩ := extract_gcd a b
  set g := gcd a b with hgdef
  have hcop : IsCoprime a' b' := (gcd_isUnit_iff a' b').1 hu
  have hgc : g ∣ c := by
    have : g ^ 3 ∣ c ^ 3 := by
      refine ⟨-(a' ^ 3 + b' ^ 3), ?_⟩
      rw [ha', hb'] at h
      linear_combination h
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num)).1 this
  obtain ⟨c', hc'⟩ := hgc
  have h' : a' ^ 3 + b' ^ 3 + c' ^ 3 = 0 := by
    have : g ^ 3 * (a' ^ 3 + b' ^ 3 + c' ^ 3) = 0 := by
      rw [ha', hb', hc'] at h
      linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hg)
  obtain ⟨d1, d2, d3⟩ := natDegree_triple h3 a' b' c' hcop h'
  refine ⟨g, a'.coeff 0, b'.coeff 0, c'.coeff 0, ?_, ?_, ?_⟩
  · rw [← eq_C_of_natDegree_eq_zero d1, mul_comm]; exact ha'
  · rw [← eq_C_of_natDegree_eq_zero d2, mul_comm]; exact hb'
  · rw [← eq_C_of_natDegree_eq_zero d3, mul_comm]; exact hc'

private lemma chart_monic (k : Type) [Field k] : (OMA.S_mo_415101.chart k).Monic :=
  monic_X_pow_add_C _ (by norm_num)

private lemma chart_natDegree (k : Type) [Field k] : (OMA.S_mo_415101.chart k).natDegree = 3 :=
  natDegree_X_pow_add_C

private lemma chart_irreducible (k : Type) [Field k] (h3 : (3 : k) ≠ 0) :
    Irreducible (OMA.S_mo_415101.chart k) := by
  set l : Polynomial (Polynomial k) := X - C (-X) with hl
  have hlp : Prime l := prime_X_sub_C _
  have hl0 : l ≠ 0 := hlp.ne_zero
  have hPprime : (Ideal.span {l}).IsPrime := (Ideal.span_singleton_prime hl0).2 hlp
  have hfac : (X ^ 3 + C (X ^ 3) : Polynomial (Polynomial k))
      = l * (X ^ 2 - C X * X + C (X ^ 2)) := by
    rw [hl]; simp only [map_neg, map_pow]; ring
  have hE : (OMA.S_mo_415101.chart k).IsEisensteinAt (Ideal.span {l}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [(chart_monic k).leadingCoeff]
      exact fun h => hPprime.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · intro n hn
      rw [chart_natDegree] at hn
      unfold OMA.S_mo_415101.chart
      rw [coeff_add, coeff_X_pow, coeff_C, if_neg hn.ne, zero_add]
      split_ifs
      · rw [Ideal.mem_span_singleton, hfac]
        exact dvd_mul_right _ _
      · exact Ideal.zero_mem _
    · have hc0 : (OMA.S_mo_415101.chart k).coeff 0 = X ^ 3 + C (X ^ 3) := by
        unfold OMA.S_mo_415101.chart
        rw [coeff_add, coeff_X_pow, coeff_C]
        simp
      rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hfac, pow_two,
        mul_dvd_mul_iff_left hl0, hl, dvd_iff_isRoot]
      intro h
      have h' : (3 : Polynomial k) * X ^ 2 = 0 := by
        have := h
        simp only [IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
        linear_combination this
      have := congrArg (fun p : Polynomial k => p.coeff 2) h'
      simp only [coeff_zero] at this
      rw [show (3 : Polynomial k) = C 3 from (map_ofNat C 3).symm, coeff_C_mul, coeff_X_pow] at this
      simp at this
      exact h3 this
  exact hE.irreducible hPprime (chart_monic k).isPrimitive (by rw [chart_natDegree]; norm_num)

private lemma regular_pair {k : Type} [Field k] {M : Type} [AddCommGroup M]
    [Module (Polynomial (Polynomial k)) M] (b : Module.Basis (Fin 3) (Polynomial (Polynomial k)) M) :
    RingTheory.Sequence.IsRegular M [(C X : Polynomial (Polynomial k)), X] := by
  set x : Polynomial (Polynomial k) := C X with hx
  have hx0 : x ≠ 0 := by rw [hx]; simp [X_ne_zero]
  have hxp : Prime x := by
    rw [hx]; exact prime_C_iff.2 prime_X
  have hxy : ¬ x ∣ (X : Polynomial (Polynomial k)) := by
    rw [hx, C_dvd_iff_dvd_coeff]
    intro h
    have := h 1
    rw [coeff_X_one] at this
    exact not_isUnit_X (isUnit_of_dvd_one this)
  have reg1 : IsSMulRegular M x := by
    intro m n hmn
    apply b.repr.injective
    ext1 i
    have := congrArg (fun z => b.repr z i) hmn
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hx0 this
  have reg2 : IsSMulRegular (QuotSMulTop x M) (X : Polynomial (Polynomial k)) := by
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 ?_
    intro m hm
    rw [Submodule.mem_smul_pointwise_iff_exists] at hm ⊢
    obtain ⟨n, -, hn⟩ := hm
    have hdvd : ∀ i, x ∣ b.repr m i := by
      intro i
      have := congrArg (fun z => b.repr z i) hn
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
      exact (hxp.dvd_or_dvd ⟨_, this.symm⟩).resolve_left hxy
    choose c hc using hdvd
    refine ⟨∑ i, c i • b i, Submodule.mem_top, ?_⟩
    conv_rhs => rw [← b.sum_repr m]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i, mul_smul]
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨reg1, ?_⟩
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨reg2, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  · intro h
    have hmem : b 0 ∈ Ideal.ofList [x, (X : Polynomial (Polynomial k))] •
        (⊤ : Submodule (Polynomial (Polynomial k)) M) := by
      rw [← h]; exact Submodule.mem_top
    let ev : Polynomial (Polynomial k) →+* k := (evalRingHom 0).comp (evalRingHom 0)
    have key : ∀ z ∈ Ideal.ofList [x, (X : Polynomial (Polynomial k))] •
        (⊤ : Submodule (Polynomial (Polynomial k)) M), ev (b.repr z 0) = 0 := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr n _
        have hr0 : ev r = 0 := by
          have : Ideal.ofList [x, (X : Polynomial (Polynomial k))] ≤ RingHom.ker ev := by
            unfold Ideal.ofList
            rw [Ideal.span_le]
            intro s hs
            simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hs
            rcases hs with rfl | rfl
            · simp [ev, hx]
            · simp [ev]
          exact this hr
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hr0, zero_mul]
      · intro p q hp hq
        rw [map_add, Finsupp.add_apply, map_add, hp, hq, add_zero]
    have := key _ hmem
    rw [b.repr_self, Finsupp.single_eq_same, map_one] at this
    exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_415101.main := by
  intro k _ h3
  have pb := AdjoinRoot.powerBasis' (chart_monic k)
  have hdim : (AdjoinRoot.powerBasis' (chart_monic k)).dim = 3 := by
    rw [AdjoinRoot.powerBasis'_dim, chart_natDegree]
  let b : Module.Basis (Fin 3) (Polynomial (Polynomial k)) (AdjoinRoot (OMA.S_mo_415101.chart k)) :=
    (AdjoinRoot.powerBasis' (chart_monic k)).basis.reindex (finCongr hdim)
  refine ⟨⟨?_, Module.Free.of_basis b, ?_, regular_pair b⟩, ?_, ?_, curve_on_ruling h3, ?_⟩
  · exact AdjoinRoot.isDomain_of_prime (chart_irreducible k h3).prime
  · rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  · intro x y z
    constructor
    · rintro ⟨hx, hy, hz⟩
      exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hx).resolve_left h3),
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hy).resolve_left h3),
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_left h3)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  · intro x y z w s t h
    refine ⟨by linear_combination s ^ 3 * h, by simp⟩
  · rintro ⟨a, b, c, s, t, l, m, h, hl, hm, has, -, hcs, -, -, hct⟩
    obtain ⟨g, u, v, w, ha, -, hc⟩ := curve_on_ruling h3 a b c h
    rw [ha, eval_mul, eval_C] at has
    rw [hc, eval_mul, eval_C] at hcs hct
    have hg : g.eval s ≠ 0 := fun h0 => hl (by rw [← has, h0, mul_zero])
    have hw : w = 0 := (mul_eq_zero.1 hcs).resolve_right hg
    rw [hw, zero_mul] at hct
    exact hm (neg_eq_zero.1 hct.symm)
