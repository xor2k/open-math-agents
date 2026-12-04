import OMAStatements.S_mo_311551
open OMA.S_mo_311551
open scoped BigOperators

def oma311551Elem {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, d i

lemma oma311551Newton {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    (k : ℝ) * oma311551Elem d k =
      (-1) ^ (k + 1) *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k with p.1 < k,
          (-1) ^ p.1 * oma311551Elem d p.1 * (∑ i, d i ^ p.2) := by
  classical
  have he (j : ℕ) :
      MvPolynomial.eval d (MvPolynomial.esymm (Fin n) ℝ j) = oma311551Elem d j := by
    simp [MvPolynomial.esymm, oma311551Elem]
  have hp (j : ℕ) :
      MvPolynomial.eval d (MvPolynomial.psum (Fin n) ℝ j) = ∑ i, d i ^ j := by
    simp [MvPolynomial.psum]
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, he, hp] using
    congrArg (MvPolynomial.eval d) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)

lemma oma311551ElemEq {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∀ k ≤ n, oma311551Elem a k = oma311551Elem b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hz : k = 0
    · subst k
      simp [oma311551Elem]
    apply mul_left_cancel₀ (a := (k : ℝ)) (by exact_mod_cast hz)
    rw [oma311551Newton a k, oma311551Newton b k]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have ha : p.1 + p.2 = k := by simpa using hm.1
    rw [ih p.1 hm.2 (by omega), h p.2 (by omega) (by omega)]

lemma oma311551Poly {n : ℕ} (d : Fin n → ℝ) :
    (∏ i, (Polynomial.C (d i) + Polynomial.X)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (oma311551Elem d k) * Polynomial.X ^ (n - k) := by
  classical
  rw [Finset.prod_add, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [oma311551Elem, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_prod, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs).1,
    (Finset.mem_powersetCard.mp hs).2]
  simp

lemma oma311551Roots {n : ℕ} (a : Fin n → ℝ) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).roots = (List.ofFn a : Multiset ℝ) := by
  classical
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [Fin.univ_def]
    change (↑(List.map a (List.finRange n)) : Multiset ℝ) = _
    simp only [← List.ofFn_id, List.map_ofFn, Function.comp_id]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (a i))

lemma oma311551Sorted {n : ℕ} (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, a i ^ k = ∑ i, b i ^ k) : a = b := by
  have hn (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
      ∑ i, (-a i) ^ k = ∑ i, (-b i) ^ k := by
    calc
      _ = (-1 : ℝ) ^ k * ∑ i, a i ^ k := by
        simp only [Finset.mul_sum, ← mul_pow, neg_one_mul]
      _ = (-1 : ℝ) ^ k * ∑ i, b i ^ k := by rw [h k hk hkn]
      _ = _ := by simp only [Finset.mul_sum, ← mul_pow, neg_one_mul]
  have hp :
      (∏ i, (Polynomial.X - Polynomial.C (a i))) =
        ∏ i, (Polynomial.X - Polynomial.C (b i)) := by
    simp only [sub_eq_add_neg, add_comm Polynomial.X, ← map_neg]
    rw [oma311551Poly, oma311551Poly]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [oma311551ElemEq _ _ hn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hr := congrArg Polynomial.roots hp
  rw [oma311551Roots, oma311551Roots] at hr
  apply List.ofFn_injective
  refine List.Perm.eq_of_pairwise (le := fun x y : ℝ => y ≤ x)
    (fun x y _ _ h₁ h₂ => le_antisymm h₂ h₁) ?_ ?_ (Multiset.coe_eq_coe.mp hr)
  · exact List.pairwise_ofFn.mpr (fun i j hij => ha hij.le)
  · exact List.pairwise_ofFn.mpr (fun i j hij => hb hij.le)

lemma oma311551Diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
        A = U * Matrix.diagonal h.eigenvalues * U.transpose := by
  classical
  let U := h.eigenvectorUnitary
  have hs := h.spectral_theorem
  have h₁ := Unitary.mul_star_self_of_mem U.property
  have h₂ := Unitary.star_mul_self_of_mem U.property
  refine ⟨U, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h₁
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h₂
  · simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc] using hs

lemma oma311551Trace {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hu : U * U.transpose = 1) (ht : U.transpose * U = 1) (k : ℕ) :
    ((U * Matrix.diagonal d * U.transpose) ^ k).trace = ∑ i, d i ^ k := by
  let D := Matrix.diagonal d
  have hp (j : ℕ) : (U * D * U.transpose) ^ j = U * D ^ j * U.transpose := by
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc U.transpose U, ht, one_mul]
  change ((U * D * U.transpose) ^ k).trace = _
  rw [hp, Matrix.trace_mul_comm (U * D ^ k) U.transpose, ← mul_assoc, ht, one_mul]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal]

theorem OMA.solution : type_of% @OMA.S_mo_311551.main := by
  classical
  intro n A B hA hB htr
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hA
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hB
  obtain ⟨U, hu, hut, hUA⟩ := oma311551Diag hAh
  obtain ⟨V, hv, hvt, hVB⟩ := oma311551Diag hBh
  let m := Fintype.card (Fin n)
  let e : Fin m ≃ Fin n := Fintype.equivOfCardEq (by simp [m])
  have he {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) :
      hC.eigenvalues = hC.eigenvalues₀ ∘ e.symm := rfl
  have hs {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) (k : ℕ) :
      ∑ i, hC.eigenvalues₀ i ^ k = ∑ i, hC.eigenvalues i ^ k := by
    rw [he]
    exact (Equiv.sum_comp e.symm (fun i => hC.eigenvalues₀ i ^ k)).symm
  have hsort : hAh.eigenvalues₀ = hBh.eigenvalues₀ := by
    apply oma311551Sorted _ _ hAh.eigenvalues₀_antitone hBh.eigenvalues₀_antitone
    intro k hk hkn
    have hh := htr k hk (by simpa using hkn)
    rw [hUA, hVB, oma311551Trace U _ hu hut, oma311551Trace V _ hv hvt] at hh
    simpa only [hs] using hh
  have hd : hAh.eigenvalues = hBh.eigenvalues := by rw [he hAh, he hBh, hsort]
  refine ⟨U * V.transpose, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
    rw [← mul_assoc V.transpose V, hvt, one_mul, hu]
  · rw [hUA, hVB, hd]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
    simp only [← mul_assoc U.transpose U, hut, one_mul]
