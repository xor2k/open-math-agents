import OMAStatements.S_mo_151304

open OMA.S_mo_151304
open MvPolynomial

namespace Sol_mo_151304

theorem sol : type_of% @OMA.S_mo_151304.main := by
  intro K _ n d hd G hG hGB
  set I := Ideal.span (gens K n d) with hI
  -- the power of the last variable lies in the ideal
  have chain : ∀ i : Fin (n + 1),
      (Ideal.Quotient.mk I) (X i) = (Ideal.Quotient.mk I) (X (Fin.last n)) ^ d ^ (n - i.val) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      have h1 : (Ideal.Quotient.mk I) (X i.castSucc) = (Ideal.Quotient.mk I) (X i.succ ^ d) := by
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      rw [h1, map_pow, ih, ← pow_mul, ← pow_succ]
      congr 2
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  have mem : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ d ^ n ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have h0 := chain 0
    simp only [Fin.val_zero, Nat.sub_zero] at h0
    rw [← h0, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have ne : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ d ^ n ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  obtain ⟨g, hgG, hg0, hle⟩ := hGB _ mem ne
  refine ⟨g, hgG, ?_⟩
  have degX : MonomialOrder.lex.degree ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ d ^ n)
      = Finsupp.single (Fin.last n) (d ^ n) := by
    classical
    rw [X_pow_eq_monomial, MonomialOrder.degree_monomial, if_neg (one_ne_zero (α := K))]
  rw [degX] at hle
  -- every monomial of g involves only the last variable
  have pure : ∀ e ∈ g.support, ∀ j : Fin (n + 1), j ≠ Fin.last n → e j = 0 := by
    intro e he j hj
    by_contra hne
    have hex : ∃ j : Fin (n + 1), j ≠ Fin.last n ∧ e j ≠ 0 := ⟨j, hj, hne⟩
    classical
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j => j ≠ Fin.last n ∧ e j ≠ 0
    have hS : S.Nonempty := ⟨j, by simp [S, hj, hne]⟩
    let m := S.min' hS
    have hm : m ≠ Fin.last n ∧ e m ≠ 0 := by
      simpa [S] using S.min'_mem hS
    have hmlt : m < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hm.1
    have lt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree g) < MonomialOrder.lex.toSyn e := by
      rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
      refine ⟨m, fun k hk => ?_, ?_⟩
      · have hkl : k ≠ Fin.last n := ne_of_lt (lt_trans hk hmlt)
        have hek : e k = 0 := by
          by_contra hc
          have : m ≤ k := S.min'_le k (by simp [S, hkl, hc])
          exact absurd hk (not_lt.2 this)
        have hgk : MonomialOrder.lex.degree g k = 0 := by
          have := hle k
          rw [Finsupp.single_eq_of_ne hkl] at this
          omega
        simp [hek, hgk]
      · have hgm : MonomialOrder.lex.degree g m = 0 := by
          have := hle m
          rw [Finsupp.single_eq_of_ne hm.1] at this
          omega
        change MonomialOrder.lex.degree g m < e m
        rw [hgm]
        exact Nat.pos_of_ne_zero hm.2
    exact absurd (MonomialOrder.lex.le_degree he) (not_le.2 lt)
  have single : ∀ e ∈ g.support, e = Finsupp.single (Fin.last n) (e (Fin.last n)) := by
    intro e he
    ext j
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · rw [Finsupp.single_eq_of_ne hj, pure e he j hj]
  -- the leading exponent
  set a := MonomialOrder.lex.degree g (Fin.last n) with ha
  have lead : MonomialOrder.lex.degree g ∈ g.support :=
    MonomialOrder.lex.degree_mem_support hg0
  have lead_eq : MonomialOrder.lex.degree g = Finsupp.single (Fin.last n) a := single _ lead
  -- substitution x_i -> T ^ (d ^ (n - i)) modulo T ^ (d ^ n)
  let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] Polynomial K :=
    aeval fun i => Polynomial.X ^ d ^ (n - i.val)
  have hker : ∀ p ∈ I, (Polynomial.X : Polynomial K) ^ d ^ n ∣ φ p := by
    intro p hp
    rw [← Ideal.mem_span_singleton]
    have : I ≤ Ideal.comap φ (Ideal.span {(Polynomial.X : Polynomial K) ^ d ^ n}) := by
      rw [hI, Ideal.span_le]
      rintro q (rfl | ⟨i, rfl⟩)
      · simp [φ, Ideal.mem_span_singleton]
      · have : φ (X i.castSucc - X i.succ ^ d) = 0 := by
          simp only [φ, map_sub, map_pow, aeval_X, ← pow_mul, ← pow_succ]
          rw [sub_eq_zero]
          congr 2
          have := i.isLt
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        simp [Ideal.mem_comap, this]
    exact this hp
  have hdiv := hker g (hG g hgG)
  have coeffa : (φ g).coeff a = g.coeff (MonomialOrder.lex.degree g) := by
    have expand : φ g = ∑ e ∈ g.support,
        Polynomial.C (g.coeff e) * Polynomial.X ^ (e (Fin.last n)) := by
      conv_lhs => rw [g.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have : monomial e (g.coeff e)
          = C (g.coeff e) * X (Fin.last n) ^ (e (Fin.last n)) := by
        rw [C_mul_X_pow_eq_monomial, ← single e he]
      rw [this, map_mul, map_pow]
      simp [φ, Polynomial.C_eq_algebraMap]
    rw [expand, Polynomial.finsetSum_coeff, Finset.sum_eq_single (MonomialOrder.lex.degree g)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos ha]
    · intro e he hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h
      apply hne
      rw [single e he, lead_eq, h]
    · intro h; exact absurd lead h
  have hc : (φ g).coeff a ≠ 0 := by
    rw [coeffa]; exact mem_support_iff.1 lead
  have hda : d ^ n ≤ a := by
    by_contra h
    exact hc (Polynomial.X_pow_dvd_iff.1 hdiv a (by omega))
  have := le_totalDegree lead
  rw [lead_eq, Finsupp.sum_single_index rfl] at this
  omega

end Sol_mo_151304

theorem OMA.solution : type_of% @OMA.S_mo_151304.main := by
  exact Sol_mo_151304.sol
