import OMAStatements.S_mo_412263
import Mathlib

open MvPolynomial OMA.S_mo_412263

lemma lf_smul {K σ : Type} [Field K] [Fintype σ] {e : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous e)
    (c : K) (x : σ → K) : eval (c • x) F = c ^ e * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = e := by
    have := hF (mem_support_iff.1 hs)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hdeg]; ring

section
variable {K : Type} [Field K] {m d : ℕ}

/-- The universal form, dehomogenised. -/
noncomputable def lfPhi (K : Type) [Field K] (m d : ℕ) (i : Fin (m + 1)) :
    Polynomial (MvPolynomial (Fin (m + 1) × Fin (d + 1)) K) :=
  ∑ j : Fin (d + 1), Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ)

noncomputable def lfPsi (d : ℕ) (F : MvPolynomial (Fin (m + 1)) K) :
    Polynomial (MvPolynomial (Fin (m + 1) × Fin (d + 1)) K) := aeval (lfPhi K m d) F

/-- Coefficients homogeneous of degree n and degree at most d n. -/
def LfGood (d n : ℕ) (p : Polynomial (MvPolynomial (Fin (m + 1) × Fin (d + 1)) K)) : Prop :=
  (∀ k, (p.coeff k).IsHomogeneous n) ∧ p.natDegree ≤ d * n

lemma lf_good_mul {n n' : ℕ} {p q : Polynomial (MvPolynomial (Fin (m + 1) × Fin (d + 1)) K)}
    (hp : LfGood d n p) (hq : LfGood d n' q) : LfGood d (n + n') (p * q) := by
  constructor
  · intro k
    rw [Polynomial.coeff_mul]
    exact IsHomogeneous.sum _ _ _ fun x _ => (hp.1 _).mul (hq.1 _)
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [mul_add]; exact add_le_add hp.2 hq.2

lemma lf_good_C (c : K) : LfGood (m := m) d 0 (Polynomial.C (C c)) := by
  constructor
  · intro k
    rw [Polynomial.coeff_C]; split_ifs
    · exact isHomogeneous_C _ _
    · exact isHomogeneous_zero _ _ _
  · simp

lemma lf_good_phi (i : Fin (m + 1)) : LfGood d 1 (lfPhi K m d i) := by
  constructor
  · intro k
    rw [lfPhi, Polynomial.finset_sum_coeff]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]; exact isHomogeneous_X _ _
    · rw [mul_zero]; exact isHomogeneous_zero _ _ _
  · rw [mul_one, lfPhi]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; lia)

lemma lf_good_pow {p : Polynomial (MvPolynomial (Fin (m + 1) × Fin (d + 1)) K)} (hp : LfGood d 1 p) (n : ℕ) :
    LfGood d n (p ^ n) := by
  induction n with
  | zero => simpa using lf_good_C (m := m) (d := d) (1 : K)
  | succ n ih => rw [pow_succ]; exact lf_good_mul ih hp

lemma lf_good_prod (s : Fin (m + 1) → ℕ) (S : Finset (Fin (m + 1))) :
    LfGood d (∑ i ∈ S, s i) (∏ i ∈ S, lfPhi K m d i ^ s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lf_good_C (m := m) (d := d) (1 : K)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact lf_good_mul (lf_good_pow (lf_good_phi i) _) ih

lemma lf_good_psi {e : ℕ} (F : MvPolynomial (Fin (m + 1)) K) (hF : F.IsHomogeneous e) :
    LfGood d e (lfPsi d F) := by
  have key : ∀ s ∈ F.support, LfGood d e (aeval (lfPhi K m d) (monomial s (coeff s F))) := by
    intro s hs
    have hdeg : ∑ i, s i = e := by
      have := hF (mem_support_iff.1 hs)
      rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have := lf_good_mul (lf_good_C (m := m) (d := d) (coeff s F)) (lf_good_prod (K := K) (d := d) s Finset.univ)
    rw [zero_add, hdeg] at this
    exact this
  rw [lfPsi, F.as_sum, map_sum]
  constructor
  · intro k
    rw [Polynomial.finset_sum_coeff]
    exact IsHomogeneous.sum _ _ _ fun s hs => (key s hs).1 k
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (key s hs).2

lemma lf_eval (F : MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) × Fin (d + 1) → K) (s : K) :
    ((lfPsi d F).map (eval a)).eval s = eval (form a s 1) F := by
  have h : ((Polynomial.evalRingHom s).comp (Polynomial.mapRingHom (eval a))).comp
      (aeval (lfPhi K m d) : MvPolynomial (Fin (m + 1)) K →ₐ[K] _).toRingHom = eval (form a s 1) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [← Polynomial.C_eq_algebraMap, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
    · intro i
      simp [lfPhi, form, Polynomial.eval_finset_sum, Polynomial.map_sum]
  exact DFunLike.congr_fun h F

variable [Infinite K]

/-- Vanishing for all t different from zero implies vanishing at t = 0. -/
lemma lf_all (F : MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) × Fin (d + 1) → K) (s : K)
    (h : ∀ t : K, t ≠ 0 → eval (form a s t) F = 0) (t : K) : eval (form a s t) F = 0 := by
  let q : Polynomial K := aeval (fun i => ∑ j : Fin (d + 1),
    Polynomial.C (a (i, j) * s ^ (j : ℕ)) * Polynomial.X ^ (d - (j : ℕ))) F
  have hq : ∀ t, q.eval t = eval (form a s t) F := by
    intro t
    have h : (Polynomial.evalRingHom t).comp (aeval (fun i => ∑ j : Fin (d + 1),
        Polynomial.C (a (i, j) * s ^ (j : ℕ)) * Polynomial.X ^ (d - (j : ℕ))) :
          MvPolynomial (Fin (m + 1)) K →ₐ[K] _).toRingHom = eval (form a s t) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [form, Polynomial.eval_finset_sum]
    exact DFunLike.congr_fun h F
  have h0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.finite_singleton (0 : K)).infinite_compl
    intro t ht
    change q.eval t = 0
    rw [hq]; exact h t ht
  rw [← hq, h0, Polynomial.eval_zero]

lemma lf_scale (a : Fin (m + 1) × Fin (d + 1) → K) (s t : K) (ht : t ≠ 0) :
    form a s t = t ^ d • form a (s / t) 1 := by
  funext i
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ d := by have := j.2; lia
  have : t ^ d = t ^ (j : ℕ) * t ^ (d - (j : ℕ)) := by rw [← pow_add]; congr 1; lia
  rw [this, div_pow]; field_simp; simp

lemma lf_liesIn_iff {e : ℕ} (F : MvPolynomial (Fin (m + 1)) K) (hF : F.IsHomogeneous e)
    (a : Fin (m + 1) × Fin (d + 1) → K) :
    LiesIn F a ↔ ∀ k : Fin (d * e + 1), eval a ((lfPsi d F).coeff k) = 0 := by
  constructor
  · intro h k
    have h0 : (lfPsi d F).map (eval a) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := Set.univ) ?_ Set.infinite_univ
      intro s _
      change Polynomial.eval s _ = 0
      rw [lf_eval]; exact h s 1
    have := congrArg (fun p => Polynomial.coeff p k) h0
    simpa using this
  · intro h
    have h0 : (lfPsi d F).map (eval a) = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k < d * e + 1
      · exact h ⟨k, hk⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (lf_good_psi (d := d) F hF).2; lia), map_zero]
    intro s t
    refine lf_all F a s ?_ t
    intro t ht
    rw [lf_scale a s t ht]
    have h1 : eval (form a (s / t) 1) F = 0 := by rw [← lf_eval, h0, Polynomial.eval_zero]
    rw [lf_smul hF, h1, mul_zero]
end

/-- Krull height bound: fewer positive degree forms than variables have a nonzero common zero. -/
lemma lf_common_zero {K σ : Type} [Field K] [IsAlgClosed K] [Fintype σ] {N e : ℕ} (he : 0 < e)
    (G : Fin N → MvPolynomial σ K) (hG : ∀ k, (G k).IsHomogeneous e) (hN : N < Fintype.card σ) :
    ∃ a : σ → K, a ≠ 0 ∧ ∀ k, eval a (G k) = 0 := by
  by_contra hcon
  push Not at hcon
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range G)
  let m0 : Ideal (MvPolynomial σ K) := RingHom.ker (eval (0 : σ → K))
  haveI hm0 : m0.IsPrime := RingHom.ker_isPrime _
  have hI0 : I ≤ m0 := by
    rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
    have := lf_smul (hG k) (0 : K) (0 : σ → K)
    rw [zero_smul, zero_pow he.ne', zero_mul] at this
    exact this
  have hmin : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0, hI0⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ -
    intro p hp
    have hrad : p ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I]
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have hx0 : x = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hcon x hne
        apply hk
        have := hx (G k) (Ideal.subset_span ⟨k, rfl⟩)
        simpa [MvPolynomial.aeval_eq_eval] using this
      rw [hx0, MvPolynomial.aeval_eq_eval]
      exact hp
    exact hQ.radical_le_iff.2 hIQ hrad
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range G) hmin
  have h2 : (Set.range G).ncard ≤ N := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  have hdim : ringKrullDim (MvPolynomial σ K) = Fintype.card σ := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_eq_fintype_card]
  haveI : FiniteRingKrullDim (MvPolynomial σ K) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hdim]
    exact ⟨WithBot.natCast_ne_bot _, fun h => ENat.coe_ne_top (Fintype.card σ) (WithBot.coe_injective h)⟩
  obtain ⟨m, hm, hmh⟩ := Ideal.exists_isMaximal_height (R := MvPolynomial σ K)
  obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := K)).1 hm
  have tr : ∀ c : σ → K, ∀ p, aeval (fun i => X i + C (c i)) (aeval (fun i => X i - C (c i)) p) = (p : MvPolynomial σ K) := by
    intro c p
    have : (aeval (fun i => X i + C (c i)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K).comp
        (aeval (fun i => X i - C (c i))) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i; simp [← MvPolynomial.algebraMap_eq]
    exact DFunLike.congr_fun this p
  have tr' : ∀ c : σ → K, ∀ p, aeval (fun i => X i - C (c i)) (aeval (fun i => X i + C (c i)) p) = (p : MvPolynomial σ K) := by
    intro c p
    have : (aeval (fun i => X i - C (c i)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K).comp
        (aeval (fun i => X i + C (c i))) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i; simp [← MvPolynomial.algebraMap_eq]
    exact DFunLike.congr_fun this p
  let T : MvPolynomial σ K ≃+* MvPolynomial σ K :=
    { (aeval (fun i => X i + C (x i)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K).toRingHom with
      invFun := aeval (fun i => X i - C (x i))
      left_inv := tr' x
      right_inv := tr x }
  have hT : m0.comap T = m := by
    ext p
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff, Ideal.mem_comap, RingHom.mem_ker]
    have : (eval (0 : σ → K)).comp T.toRingHom = eval x := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [T, MvPolynomial.algebraMap_eq]
      · intro i; simp [T]
    have h3 := DFunLike.congr_fun this p
    rw [MvPolynomial.aeval_eq_eval]
    change _ = _ ↔ eval x p = 0
    rw [← h3]; rfl
  have h4 : m0.height = m.height := by rw [← hT]; exact (RingEquiv.height_comap T m0).symm
  rw [hdim, ← h4] at hmh
  have h5 : m0.height = (Fintype.card σ : ℕ∞) := by exact_mod_cast hmh
  rw [h5] at h1
  have h6 : Fintype.card σ ≤ (Set.range G).ncard := by exact_mod_cast h1
  lia

section
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma lf_exists_morphism (d : ℕ) : ∃ a : Fin (2 + 1) × Fin (d + 1) → K, IsMorphism a := by
  refine ⟨fun q => if q.1 = 0 then (if q.2 = Fin.last d then 1 else 0) else
    if q.1 = 1 then (if q.2 = 0 then 1 else 0) else 0, ?_⟩
  rintro s t (hs | ht)
  · refine ⟨0, ?_⟩
    simp [form, hs]
  · refine ⟨1, ?_⟩
    simp [form, ht]

/-- The univariate polynomial of the i-th form. -/
noncomputable def lfPoly {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K) (i : Fin (m + 1)) : Polynomial K :=
  ∑ j : Fin (d + 1), Polynomial.C (a (i, j)) * Polynomial.X ^ (j : ℕ)

lemma lf_poly_eval {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K) (i : Fin (m + 1)) (s : K) :
    (lfPoly a i).eval s = form a s 1 i := by
  simp [lfPoly, form, Polynomial.eval_finset_sum]

lemma lf_poly_coeff {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K) (i : Fin (m + 1)) (j : Fin (d + 1)) :
    (lfPoly a i).coeff j = a (i, j) := by
  rw [lfPoly, Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
    exact fun h => hb (Fin.ext h.symm)
  · simp

/-- Coprime polynomial solutions of the Fermat equation are constant, also when some of them vanish. -/
lemma lf_flt {n : ℕ} (hn : 3 ≤ n) {p q r : Polynomial K} (hc : IsCoprime p q) (h : p ^ n + q ^ n = r ^ n) :
    p.natDegree = 0 ∧ q.natDegree = 0 ∧ r.natDegree = 0 := by
  have hn0 : n ≠ 0 := by lia
  have unit : ∀ u v : Polynomial K, IsUnit u → u ^ n = v ^ n → u.natDegree = 0 ∧ v.natDegree = 0 := by
    intro u v hu huv
    refine ⟨Polynomial.natDegree_eq_zero_of_isUnit hu, Polynomial.natDegree_eq_zero_of_isUnit ?_⟩
    exact (isUnit_pow_iff hn0).1 (huv ▸ hu.pow n)
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : IsUnit q := isCoprime_zero_left.1 hc
    rw [zero_pow hn0, zero_add] at h
    obtain ⟨h1, h2⟩ := unit q r hq h
    exact ⟨by simp, h1, h2⟩
  rcases eq_or_ne q 0 with rfl | hq
  · have hp : IsUnit p := isCoprime_zero_right.1 hc
    rw [zero_pow hn0, add_zero] at h
    obtain ⟨h1, h2⟩ := unit p r hp h
    exact ⟨h1, by simp, h2⟩
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_pow hn0] at h
    have h1 : IsCoprime (p ^ n) (q ^ n) := hc.pow
    have h2 : p ^ n = -q ^ n := by linear_combination h
    rw [h2, IsCoprime.neg_left_iff, isCoprime_self, isUnit_pow_iff hn0] at h1
    have h3 : IsUnit p := by
      rw [← isUnit_pow_iff hn0, h2]; exact (h1.pow n).neg
    exact ⟨Polynomial.natDegree_eq_zero_of_isUnit h3, Polynomial.natDegree_eq_zero_of_isUnit h1, by simp⟩
  exact Polynomial.flt hn (by exact_mod_cast hn0) hp hq hr hc h

lemma lf_fermat {n d : ℕ} (hn : 3 ≤ n) (a : Fin (2 + 1) × Fin (d + 1) → K) (hm : IsMorphism a)
    (h : LiesIn (X 0 ^ n + X 1 ^ n - X 2 ^ n) a) : d = 0 := by
  have hn0 : n ≠ 0 := by lia
  have heq : ∀ s t, form a s t 0 ^ n + form a s t 1 ^ n = form a s t 2 ^ n := by
    intro s t; have := h s t; simp only [map_sub, map_add, map_pow, eval_X] at this
    linear_combination this
  have hpoly : lfPoly a 0 ^ n + lfPoly a 1 ^ n = lfPoly a 2 ^ n := by
    apply Polynomial.funext; intro s
    simp only [Polynomial.eval_add, Polynomial.eval_pow, lf_poly_eval]; exact heq s 1
  have hcop : IsCoprime (lfPoly a 0) (lfPoly a 1) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro s
    by_contra hcon
    push Not at hcon
    simp only [Polynomial.coe_aeval_eq_eval, lf_poly_eval] at hcon
    obtain ⟨i, hi⟩ := hm s 1 (Or.inr one_ne_zero)
    have h2 := heq s 1
    rw [hcon.1, hcon.2, zero_pow hn0, zero_add] at h2
    have h3 := pow_eq_zero_iff hn0 |>.1 h2.symm
    fin_cases i
    · exact hi hcon.1
    · exact hi hcon.2
    · exact hi h3
  obtain ⟨h0, h1, h2⟩ := lf_flt hn hcop hpoly
  by_contra hd
  obtain ⟨i, hi⟩ := hm 1 0 (Or.inl one_ne_zero)
  apply hi
  have hdeg : (lfPoly a i).natDegree = 0 := by fin_cases i <;> assumption
  have hlast : a (i, Fin.last d) = 0 := by
    rw [← lf_poly_coeff a]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg, Fin.val_last]; lia)
  rw [form, Finset.sum_eq_single (Fin.last d)]
  · simp [hlast]
  · intro j _ hj
    have : d - (j : ℕ) ≠ 0 := by
      have := Fin.val_lt_last hj; lia
    simp [zero_pow this]
  · simp
end

theorem OMA.solution : type_of% @OMA.S_mo_412263.main := by
  intro K _ _ _
  refine ⟨?_, fun n d hn => ⟨lf_exists_morphism d, fun a hm h => lf_fermat hn a hm h⟩⟩
  intro m d e F hF
  refine ⟨fun k => (lfPsi d F).coeff k, fun k => (lf_good_psi F hF).1 k, lf_liesIn_iff F hF, ?_, ?_⟩
  · intro P hP
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range _) hP).trans ?_
    have h2 : (Set.range fun k : Fin (d * e + 1) => (lfPsi d F).coeff k).ncard ≤ d * e + 1 := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    exact_mod_cast h2
  · intro he hlt
    obtain ⟨a, ha, h⟩ := lf_common_zero he (fun k : Fin (d * e + 1) => (lfPsi d F).coeff k)
      (fun k => (lf_good_psi F hF).1 k) (by simpa using hlt)
    exact ⟨a, ha, (lf_liesIn_iff F hF a).2 h⟩
