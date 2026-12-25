import OMAStatements.S_mo_444864

/-!
Source: https://mathoverflow.net/questions/444864
Credit: @Kay0k1

Lifting Poisson commuting polynomials to Moyal-Weyl commuting ones, with the Moyal product defined as the finite bidifferential series with parameter t = hbar/2. (1) In any number of degrees of freedom, if one of two polynomials has degree at most 2 then the Moyal commutator equals hbar times the Poisson bracket, so Poisson commutation lifts with no correction. (2) This fails in degree 3 already for one degree of freedom: for H = x^3 + p^3 the functions H and H^2 Poisson commute but their Moyal commutator is nonzero. (3) The obstruction there is removed by a quantum correction: H^2 + 9 hbar^2 x p (which equals H star H) Moyal commutes with H. Scope: polynomial symbols; no general existence or obstruction theorem for integrable systems with n degrees of freedom.
-/

open MvPolynomial OMA.S_mo_444864

namespace Aux444864

variable {n : ℕ}

lemma D_zero (l : List (V n)) : D l (0 : A n) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [D] using ih

lemma D_add (l : List (V n)) (f g : A n) : D l (f + g) = D l f + D l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    change D l (pderiv i (f + g)) = D l (pderiv i f) + D l (pderiv i g)
    rw [map_add, ih]

lemma D_sum {ι : Type} (l : List (V n)) (s : Finset ι) (f : ι → A n) :
    D l (∑ x ∈ s, f x) = ∑ x ∈ s, D l (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D_add, ih]

lemma D_monomial (l : List (V n)) (s : V n →₀ ℕ) (a : ℂ) (h : s.degree < l.length) :
    D l (monomial s a) = 0 := by
  induction l generalizing s a with
  | nil => simp at h
  | cons i l ih =>
    change D l (pderiv i (monomial s a)) = 0
    rw [pderiv_monomial]
    by_cases hi : s i = 0
    · simp [hi, D_zero]
    · apply ih
      have hs : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
        tsub_add_cancel_of_le (by
          rw [Finsupp.single_le_iff]; omega)
      have := congrArg Finsupp.degree hs
      rw [map_add, Finsupp.degree_single] at this
      simp only [List.length_cons] at h
      omega

lemma D_deg (l : List (V n)) (f : A n) (h : f.totalDegree < l.length) : D l f = 0 := by
  conv_lhs => rw [f.as_sum]
  rw [D_sum]
  refine Finset.sum_eq_zero fun s hs => D_monomial _ _ _ (lt_of_le_of_lt ?_ h)
  exact le_totalDegree hs

lemma bi_left (k : ℕ) (f g : A n) (h : f.totalDegree < k) : bi k f g = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [D_deg (List.ofFn a) f (by simpa using h), zero_mul, smul_zero]

lemma bi_right (k : ℕ) (f g : A n) (h : g.totalDegree < k) : bi k f g = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [D_deg (List.ofFn fun i => ((a i).1, !(a i).2)) g (by simpa using h), mul_zero, smul_zero]

lemma bi_symm (k : ℕ) (f g : A n) : bi k g f = (-1 : ℂ) ^ k • bi k f g := by
  unfold bi
  rw [Finset.smul_sum]
  let e : (Fin k → V n) ≃ (Fin k → V n) :=
    Function.Involutive.toPerm (fun a i => ((a i).1, !(a i).2))
      (fun a => by funext i; simp)
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h1 : (fun i => ((e a i).1, !(e a i).2)) = a := by
    funext i; simp [e, Function.Involutive.toPerm]
  have h2 : (fun i => ((a i).1, !(a i).2)) = e a := rfl
  rw [h1, h2, smul_smul, mul_comm (D (List.ofFn a) g)]
  congr 1
  have : ∀ i, (if (a i).2 then (-1 : ℂ) else 1) = -1 * (if (e a i).2 then (-1 : ℂ) else 1) := by
    intro i
    have : (e a i).2 = !(a i).2 := rfl
    rw [this]; cases (a i).2 <;> simp
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib]
  simp

lemma star_eq (t : ℂ) (f g : A n) (M : ℕ) (h : ∀ k, M ≤ k → bi k f g = 0) :
    mstar t f g = ∑ k ∈ Finset.range M, (t ^ k / k.factorial) • bi k f g := by
  unfold mstar
  set N := f.totalDegree + g.totalDegree + 1 with hN
  have h' : ∀ k, N ≤ k → bi k f g = 0 := fun k hk => bi_left k f g (by omega)
  have key : ∀ P : ℕ, (∀ k, P ≤ k → bi k f g = 0) → ∀ Q, P ≤ Q →
      ∑ k ∈ Finset.range P, (t ^ k / k.factorial) • bi k f g
        = ∑ k ∈ Finset.range Q, (t ^ k / k.factorial) • bi k f g := by
    intro P hP Q hPQ
    refine Finset.sum_subset (Finset.range_mono hPQ) fun k _ hk => ?_
    rw [hP k (by simpa using hk), smul_zero]
  rw [key N h' (max N M) (le_max_left _ _), key M h (max N M) (le_max_right _ _)]

lemma bi_zero (f g : A n) : bi 0 f g = f * g := by
  simp [bi, D]

lemma bi_succ (k : ℕ) (f g : A n) :
    bi (k + 1) f g = ∑ i : V n, (if i.2 then (-1 : ℂ) else 1) •
      bi k (pderiv i f) (pderiv (i.1, !i.2) g) := by
  unfold bi
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => V n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (Fin.consEquiv (fun _ : Fin (k + 1) => V n)) (i, a) = Fin.cons i a := rfl
  rw [e, smul_smul, Fin.prod_univ_succ]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

lemma quad (t : ℂ) (f g : A n) (hg : g.totalDegree ≤ 2) :
    mcomm t f g = (2 * t) • bi 1 f g := by
  have h1 : ∀ k, 3 ≤ k → bi k f g = 0 := fun k hk => bi_right k f g (by omega)
  have h2 : ∀ k, 3 ≤ k → bi k g f = 0 := fun k hk => bi_left k g f (by omega)
  unfold mcomm
  rw [star_eq t f g 3 h1, star_eq t g f 3 h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [bi_symm 0 f g, bi_symm 1 f g, bi_symm 2 f g]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one, neg_smul, neg_one_sq, smul_neg]
  rw [two_mul, add_smul]
  abel

lemma Hdeg : H.totalDegree ≤ 3 := by
  unfold H
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    exact (totalDegree_X_pow _ _).le

lemma c2 (i : V 1) : pderiv i (2 : A 1) = 0 := by
  rw [show (2 : A 1) = C 2 from (map_ofNat C 2).symm, pderiv_C]
lemma c3 (i : V 1) : pderiv i (3 : A 1) = 0 := by
  rw [show (3 : A 1) = C 3 from (map_ofNat C 3).symm, pderiv_C]
lemma c4 (i : V 1) : pderiv i (4 : A 1) = 0 := by
  rw [show (4 : A 1) = C 4 from (map_ofNat C 4).symm, pderiv_C]
lemma c5 (i : V 1) : pderiv i (5 : A 1) = 0 := by
  rw [show (5 : A 1) = C 5 from (map_ofNat C 5).symm, pderiv_C]
lemma c6 (i : V 1) : pderiv i (6 : A 1) = 0 := by
  rw [show (6 : A 1) = C 6 from (map_ofNat C 6).symm, pderiv_C]

lemma sumV (F : V 1 → A 1) : ∑ i, F i = F (0, true) + F (0, false) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]

lemma comm_H (t : ℂ) (g : A 1) :
    mcomm t H g = (2 * t) • bi 1 H g + (2 * (t ^ 3 / 6)) • bi 3 H g := by
  have h1 : ∀ k, 4 ≤ k → bi k H g = 0 := fun k hk => bi_left k H g (by have := Hdeg; omega)
  have h2 : ∀ k, 4 ≤ k → bi k g H = 0 := fun k hk => bi_right k g H (by have := Hdeg; omega)
  unfold mcomm
  rw [star_eq t H g 4 h1, star_eq t g H 4 h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [bi_symm 0 H g, bi_symm 1 H g, bi_symm 2 H g, bi_symm 3 H g]
  have f3 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have o : (-1 : ℂ) ^ 3 = -1 := by norm_num
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one, neg_smul, neg_one_sq, smul_neg, f3, o]
  rw [two_mul t, two_mul (t ^ 3 / 6), add_smul, add_smul]
  abel

end Aux444864

open Aux444864

theorem OMA.solution : type_of% @OMA.S_mo_444864.main := by
  have P1 : bi 1 H (H ^ 2) = 0 := by
    simp only [bi_succ, bi_zero, sumV, H, map_add, pderiv_pow, pderiv_mul, pderiv_X,
      Pi.single_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
      if_true, if_false, Bool.not_true, Bool.not_false, smul_eq_C_mul, map_neg, map_one]
    push_cast
    ring
  have P3 : bi 3 H (H ^ 2) = C 648 * (X (0, true) ^ 3 - X (0, false) ^ 3) := by
    have h2 : H ^ 2 = X (0, false) ^ 6 + 2 * X (0, false) ^ 3 * X (0, true) ^ 3
        + X (0, true) ^ 6 := by unfold H; ring
    rw [h2]
    simp [bi_succ, bi_zero, sumV, H, pderiv_X, pderiv_pow, pderiv_mul, Pi.single_apply, c2, c3, c4, c5, c6,
      smul_eq_C_mul, Prod.ext_iff]
    rw [show (C 648 : A 1) = 648 from map_ofNat C 648]
    ring
  have Q1 : bi 1 H (X (0, false) * X (0, true) : A 1)
      = 3 * (X (0, false) ^ 3 - X (0, true) ^ 3) := by
    simp [bi_succ, bi_zero, sumV, H, pderiv_X, pderiv_pow, pderiv_mul, Pi.single_apply,
      smul_eq_C_mul, Prod.ext_iff]
    ring
  have Q2 : bi 2 H H = 72 * (X (0, false) * X (0, true) : A 1) := by
    simp [bi_succ, bi_zero, sumV, H, pderiv_X, pderiv_pow, pderiv_mul, Pi.single_apply, c2, c3, c4, c5, c6,
      smul_eq_C_mul, Prod.ext_iff]
    ring
  refine ⟨fun n t f g hg => quad t f g hg, P1, fun t ht => ?_⟩
  have K : mcomm t H (H ^ 2) = C (216 * t ^ 3) * (X (0, true) ^ 3 - X (0, false) ^ 3) := by
    rw [comm_H, P1, P3, smul_zero, zero_add, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [K]
    intro h
    have := congrArg (MvPolynomial.eval (fun v : V 1 => if v.2 then (1 : ℂ) else 0)) h
    simp [ht] at this
  · have h1 : ∀ k, 3 ≤ k → bi k H H = 0 := by
      intro k hk
      rcases Nat.lt_or_ge k 4 with h | h
      · have : k = 3 := by omega
        subst this
        have s := bi_symm 3 H H
        have o : (-1 : ℂ) ^ 3 = -1 := by norm_num
        rw [o, neg_one_smul] at s
        have two : (2 : ℂ) • bi 3 H H = 0 := by
          rw [two_smul]; nth_rewrite 1 [s]; exact neg_add_cancel _
        exact (smul_eq_zero.mp two).resolve_left two_ne_zero
      · exact bi_left k H H (by have := Hdeg; omega)
    have b1 : bi 1 H H = 0 := by
      have s := bi_symm 1 H H
      rw [pow_one, neg_one_smul] at s
      have two : (2 : ℂ) • bi 1 H H = 0 := by
        rw [two_smul]; nth_rewrite 1 [s]; exact neg_add_cancel _
      exact (smul_eq_zero.mp two).resolve_left two_ne_zero
    rw [star_eq t H H 3 h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bi_zero, b1, Q2]
    have c : (C (36 * t ^ 2) : A 1) = C (t ^ 2 / 2) * 72 := by
      rw [show (72 : A 1) = C 72 from (map_ofNat C 72).symm, ← map_mul]; congr 1; ring
    simp [smul_eq_C_mul, Nat.factorial, sq H, c]
    ring
  · have e : C (36 * t ^ 2) * X (0, false) * X (0, true)
        = (36 * t ^ 2) • (X (0, false) * X (0, true) : A 1) := by
      rw [smul_eq_C_mul, mul_assoc]
    have add : ∀ a b : A 1, bi 1 H (a + b) = bi 1 H a + bi 1 H b := by
      intro a b
      simp only [bi_succ, bi_zero, map_add, mul_add, smul_add, Finset.sum_add_distrib]
    have sm : ∀ (c : ℂ) (a : A 1), bi 1 H (c • a) = c • bi 1 H a := by
      intro c a
      simp only [bi_succ, bi_zero, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    have deg : ((36 * t ^ 2) • (X (0, false) * X (0, true) : A 1)).totalDegree ≤ 2 := by
      refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
      simp
    have split : mcomm t H (H ^ 2 + (36 * t ^ 2) • (X (0, false) * X (0, true)))
        = mcomm t H (H ^ 2)
          + (2 * t) • bi 1 H ((36 * t ^ 2) • (X (0, false) * X (0, true) : A 1)) := by
      have b3 : bi 3 H ((36 * t ^ 2) • (X (0, false) * X (0, true) : A 1)) = 0 :=
        bi_right 3 _ _ (by omega)
      have add3 : bi 3 H (H ^ 2 + (36 * t ^ 2) • (X (0, false) * X (0, true)))
          = bi 3 H (H ^ 2) + bi 3 H ((36 * t ^ 2) • (X (0, false) * X (0, true) : A 1)) := by
        have gen : ∀ (k : ℕ) (f a b : A 1), bi k f (a + b) = bi k f a + bi k f b := by
          intro k f a b
          simp only [bi, D_add, mul_add, smul_add, Finset.sum_add_distrib]
        exact gen _ _ _ _
      rw [comm_H, comm_H t (H ^ 2), add, add3, b3, add_zero, smul_add]
      abel
    rw [e, split, K, sm, Q1]
    simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat]
    ring
