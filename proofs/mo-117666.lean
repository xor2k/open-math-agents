import OMAStatements.S_mo_117666

open OMA.S_mo_117666 Polynomial

namespace O280Cusp

variable {K : Type} [Field K]

lemma deg_of_mem {m : ℕ} {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous m)
    {e : Fin 3 →₀ ℕ} (he : e ∈ G.support) : e 0 + e 1 + e 2 = m := by
  have h := hG (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_eq_sum] at h
  simpa [Fin.sum_univ_three] using h

lemma restrict_eq (G : MvPolynomial (Fin 3) K) :
    restrictCusp G = ∑ e ∈ G.support, C (G.coeff e) * X ^ (e 0 + 3 * e 2) := by
  unfold restrictCusp
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, pow_add, pow_mul]

lemma coeff_restrict (G : MvPolynomial (Fin 3) K) (k : ℕ) :
    (restrictCusp G).coeff k =
      ∑ e ∈ G.support, if k = e 0 + 3 * e 2 then G.coeff e else 0 := by
  rw [restrict_eq, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

lemma atCusp_eq (G : MvPolynomial (Fin 3) K) :
    atCusp G = ∑ e ∈ G.support, G.coeff e * ((0 : K) ^ e 0 * (0 : K) ^ e 1) := by
  unfold atCusp
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]

lemma part2 (m : ℕ) (G : MvPolynomial (Fin 3) K) (hm : 1 ≤ m) (hG : G.IsHomogeneous m) :
    (restrictCusp G).natDegree ≤ 3 * m ∧ (restrictCusp G).coeff (3 * m) = atCusp G ∧
      (restrictCusp G).coeff (3 * m - 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_restrict]
    refine Finset.sum_eq_zero fun e he => ?_
    have := deg_of_mem hG he
    rw [if_neg]
    omega
  · rw [coeff_restrict, atCusp_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    have hd := deg_of_mem hG he
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0 <;>
      rcases Nat.eq_zero_or_pos (e 1) with h1 | h1
    · rw [if_pos (by omega), h0, h1]; simp
    · rw [if_neg (by omega), zero_pow (by omega : e 1 ≠ 0)]; simp
    · rw [if_neg (by omega), zero_pow (by omega : e 0 ≠ 0)]; simp
    · rw [if_neg (by omega), zero_pow (by omega : e 0 ≠ 0)]; simp
  · rw [coeff_restrict]
    refine Finset.sum_eq_zero fun e he => ?_
    have := deg_of_mem hG he
    rw [if_neg]
    omega

/-- The monomial x^(k mod 3) y^(m - k/3 - k mod 3) z^(k/3), restricting to t^k. -/
noncomputable def mono (m k : ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ (k % 3) * MvPolynomial.X 1 ^ (m - k / 3 - k % 3) *
    MvPolynomial.X 2 ^ (k / 3)

lemma restrict_mono (m k : ℕ) : restrictCusp (mono (K := K) m k) = X ^ k := by
  unfold restrictCusp mono
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow,
    mul_one]
  rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma part3 (m : ℕ) (g : K[X]) (hm : 1 ≤ m) (hg : g.natDegree ≤ 3 * m)
    (hc : g.coeff (3 * m - 1) = 0) :
    ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ restrictCusp G = g := by
  refine ⟨∑ k ∈ Finset.range (3 * m + 1), MvPolynomial.C (g.coeff k) * mono m k, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k < 3 * m + 1 := Finset.mem_range.mp hk
    by_cases hkm : k = 3 * m - 1
    · rw [hkm, hc, map_zero, zero_mul]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have h := (((MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 3) (k % 3)).mul
        (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 3) (m - k / 3 - k % 3))).mul
        (MvPolynomial.isHomogeneous_X_pow (R := K) (2 : Fin 3) (k / 3))).C_mul (g.coeff k)
      have e : k % 3 + (m - k / 3 - k % 3) + k / 3 = m := by omega
      rw [e] at h
      exact h
  · unfold restrictCusp
    rw [map_sum]
    conv_rhs => rw [g.as_sum_range_C_mul_X_pow' (n := 3 * m + 1) (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.aeval_C]
    have := restrict_mono (K := K) m k
    unfold restrictCusp at this
    rw [this, Polynomial.algebraMap_eq]

lemma rootPoly_monic (s : Multiset K) : (rootPoly s).Monic :=
  monic_multiset_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)

lemma rootPoly_natDegree (s : Multiset K) : (rootPoly s).natDegree = Multiset.card s :=
  natDegree_multiset_prod_X_sub_C_eq_card s

lemma part4a (m : ℕ) (G : MvPolynomial (Fin 3) K) (c : K) (s : Multiset K)
    (hm : 1 ≤ m) (hG : G.IsHomogeneous m) (h0 : atCusp G ≠ 0) (hc : c ≠ 0)
    (h : restrictCusp G = C c * rootPoly s) : Multiset.card s = 3 * m ∧ s.sum = 0 := by
  obtain ⟨hdeg, htop, hsub⟩ := part2 m G hm hG
  have hnd : (C c * rootPoly s).natDegree = Multiset.card s := by
    rw [natDegree_C_mul hc, rootPoly_natDegree]
  have hcard : Multiset.card s = 3 * m := by
    apply le_antisymm
    · rw [← hnd, ← h]; exact hdeg
    · rw [← hnd, ← h]
      apply le_natDegree_of_ne_zero
      rw [htop]; exact h0
  refine ⟨hcard, ?_⟩
  rw [h, coeff_C_mul, ← hcard, rootPoly, multiset_prod_X_sub_C_coeff_card_pred s (by omega)]
    at hsub
  have := mul_eq_zero.mp hsub
  rcases this with h1 | h1
  · exact absurd h1 hc
  · exact neg_eq_zero.mp h1

lemma part4b (m : ℕ) (s : Multiset K) (hm : 1 ≤ m) (hcard : Multiset.card s = 3 * m)
    (hs : s.sum = 0) :
    ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ atCusp G = 1 ∧
      restrictCusp G = rootPoly s := by
  have hnd : (rootPoly s).natDegree = 3 * m := by rw [rootPoly_natDegree, hcard]
  have hco : (rootPoly s).coeff (3 * m - 1) = 0 := by
    rw [rootPoly, ← hcard, multiset_prod_X_sub_C_coeff_card_pred s (by omega), hs, neg_zero]
  obtain ⟨G, hG, hres⟩ := part3 m (rootPoly s) hm hnd.le hco
  refine ⟨G, hG, ?_, hres⟩
  obtain ⟨-, htop, -⟩ := part2 m G hm hG
  rw [← htop, hres, ← hnd]
  exact rootPoly_monic s

end O280Cusp

open O280Cusp in
theorem OMA.solution : type_of% @OMA.S_mo_117666.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ x y z h
    refine ⟨fun hy => ?_, fun hy => ⟨x / y, ?_, ?_⟩⟩
    · rw [hy] at h
      have : x ^ 3 = 0 := by rw [← h]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · field_simp
    · field_simp
      rw [← h]; ring
  · intro K _ G t
    unfold restrictCusp
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      congr 1
      fin_cases i <;> simp
  · intro K _ m G hm hG
    exact part2 m G hm hG
  · intro K _ m g hm hg hc
    exact part3 m g hm hg hc
  · intro K _ m G c s hm hG h0 hc h
    exact part4a m G c s hm hG h0 hc h
  · intro K _ m s hm hcard hs
    exact part4b m s hm hcard hs
  · intro s hs m G c hm hG h0 hc h
    obtain ⟨hcard, hsum⟩ := part4a m G c _ hm hG h0 hc h
    have e : ((s.sum : ℝ) : ℂ) = (s.map Complex.ofReal).sum :=
      map_multiset_sum Complex.ofRealHom s
    rw [← e, Complex.ofReal_eq_zero] at hsum
    rw [Multiset.card_map] at hcard
    have hne : s ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    have hpos : ∀ u : Multiset ℝ, (∀ t ∈ u, 0 < t) → u ≠ 0 → 0 < u.sum := by
      intro u
      induction u using Multiset.induction_on with
      | empty => intro _ h; exact absurd rfl h
      | cons a u ih =>
        intro hu _
        rw [Multiset.sum_cons]
        have ha := hu a (Multiset.mem_cons_self a u)
        by_cases hu0 : u = 0
        · rw [hu0, Multiset.sum_zero]; linarith
        · have := ih (fun t ht => hu t (Multiset.mem_cons_of_mem ht)) hu0
          linarith
    have := hpos s hs hne
    linarith
  · obtain ⟨G, hG, h1, h2⟩ := part4b (K := ℂ) 4 (([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] :
      List ℂ) : Multiset ℂ) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨G, hG, h1, h2⟩
