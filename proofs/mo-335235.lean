import OMAStatements.S_mo_335235
import Mathlib

namespace OMA.P_mo_335235

open OMA.S_mo_335235 MvPolynomial

private lemma pderiv_brieskorn {n : ℕ} {k : Type*} [Field k] (a : Fin n → ℕ) (i : Fin n) :
    pderiv i (brieskornPoly (k := k) a) = (a i : k) • X i ^ (a i - 1) := by
  unfold brieskornPoly
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, Algebra.smul_def, map_natCast]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma jac_brieskorn_eq {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    jacIdeal (brieskornPoly (k := k) a) = Ideal.span (Set.range fun i : Fin n => X i ^ (a i - 1)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [pderiv_brieskorn, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hne : (a i : k) ≠ 0 := by exact_mod_cast (by have := ha i; omega : a i ≠ 0)
    have hmem : pderiv i (brieskornPoly (k := k) a) ∈ jacIdeal (brieskornPoly (k := k) a) :=
      Ideal.subset_span ⟨i, rfl⟩
    dsimp only
    rw [pderiv_brieskorn, Algebra.smul_def] at hmem
    have hmul := Ideal.mul_mem_left _ (C (a i : k)⁻¹) hmem
    have heq : C (a i : k)⁻¹ * (algebraMap k (MvPolynomial (Fin n) k) (a i : k) * X i ^ (a i - 1)) =
        X i ^ (a i - 1) := by
      rw [← mul_assoc, show algebraMap k _ = C from rfl, ← map_mul]
      simp [inv_mul_cancel₀ hne]
    rwa [heq] at hmul

private lemma monomial_mem_pow_ideal {n : ℕ} {k : Type*} [Field k]
    (a : Fin n → ℕ) (s : Fin n →₀ ℕ) (i : Fin n) (hge : a i - 1 ≤ s i) :
    monomial s (1 : k) ∈ Ideal.span (Set.range fun j : Fin n => (X j : MvPolynomial (Fin n) k) ^ (a j - 1)) := by
  let t : Fin n →₀ ℕ := s - Finsupp.single i (a i - 1)
  have hsum : t + Finsupp.single i (a i - 1) = s := by
    ext j
    simp only [t, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have heq : monomial s (1 : k) = monomial t 1 * X i ^ (a i - 1) := by
    rw [X_pow_eq_monomial, monomial_mul, mul_one, hsum]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma finrank_brieskorn {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ jacIdeal (brieskornPoly (k := k) a)) =
    ∏ i : Fin n, (a i - 1) := by
  rw [jac_brieskorn_eq a ha]
  set I := Ideal.span (Set.range fun i : Fin n => (X i : MvPolynomial (Fin n) k) ^ (a i - 1))
  let B := ∀ i : Fin n, Fin (a i - 1)
  let toSupp : B → (Fin n →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm (fun i => (b i).1)
  have hsupp_apply : ∀ b i, toSupp b i = (b i).1 := fun _ _ => rfl
  let φ : MvPolynomial (Fin n) k →ₗ[k] (B → k) :=
    { toFun := fun p b => coeff (toSupp b) p
      map_add' := fun p q => funext fun b => coeff_add _ _ _
      map_smul' := fun c p => funext fun b => coeff_smul _ _ _ }
  have hc_g0 : ∀ t : Fin 2 →₀ ℕ, coeff t (C (3 : k) * X 0 ^ 2 + X 1 ^ 2) =
      (if t 0 = 2 ∧ t 1 = 0 then (3 : k) else 0) + (if t 0 = 0 ∧ t 1 = 2 then 1 else 0) := by
    intro t
    rw [coeff_add, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial, coeff_monomial]
    congr 1 <;> (apply if_congr _ rfl rfl; rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [eq_comm])
  have hc_g1 : ∀ t : Fin 2 →₀ ℕ, coeff t ((X 0 : MvPolynomial (Fin 2) k) * X 1) =
      if t 0 = 1 ∧ t 1 = 1 then 1 else 0 := by
    intro t
    rw [X, X, monomial_mul, mul_one, coeff_monomial]
    apply if_congr _ rfl rfl
    rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [eq_comm]
  have hmem_ker : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun r x _ hx => ?_) hp
    · rintro _ ⟨i, rfl⟩
      funext b
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [X_pow_eq_monomial, coeff_monomial]
      split_ifs with h
      · exfalso
        have hi := congrArg (fun f => f i) h
        simp only [Finsupp.single_eq_same, hsupp_apply] at hi
        have := (b i).isLt; omega
      · rfl
    · funext b
      have hx' : ∀ b' : B, coeff (toSupp b') x = 0 := fun b' => congrFun hx b'
      change coeff (toSupp b) (r * x) = 0
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      have hsum : u + v = toSupp b := by
        simpa [Finset.mem_antidiagonal] using huv
      have hv_lt : ∀ i : Fin n, v i < a i - 1 := fun i => by
        have hi : u i + v i = (b i).1 := congrArg (fun f => f i) hsum
        have := (b i).isLt; omega
      let b' : B := fun i => ⟨v i, hv_lt i⟩
      have hv_eq : v = toSupp b' := by ext i; rfl
      rw [hv_eq, hx' b', mul_zero]
  let φQ : (MvPolynomial (Fin n) k ⧸ I) →ₗ[k] (B → k) :=
    Submodule.liftQ (I.restrictScalars k) φ fun p hp => by
      change φ p = 0; exact hmem_ker p hp
  have hbij : Function.Bijective φQ := by
    constructor
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← sub_eq_zero] at hxy ⊢
      have hdiff : φ (p - q) = 0 := by
        have h1 : φQ (Submodule.Quotient.mk (p - q)) = 0 := by
          rw [Submodule.Quotient.mk_sub, map_sub]
          exact hxy
        exact h1
      change Submodule.Quotient.mk (p - q) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change p - q ∈ I
      rw [p - q |> as_sum]
      apply Ideal.sum_mem
      intro s hs
      by_cases hlt : ∀ i : Fin n, s i < a i - 1
      · let b : B := fun i => ⟨s i, hlt i⟩
        have hb : coeff s (p - q) = 0 := by
          have := congrFun hdiff b
          simpa [φ, show toSupp b = s by ext i; rfl] using this
        have : s ∈ (p - q).support := hs
        exact absurd hb (mem_support_iff.mp this)
      · push Not at hlt
        obtain ⟨i, hi⟩ := hlt
        rw [show monomial s (coeff s (p - q)) = C (coeff s (p - q)) * monomial s 1 by
          rw [C_mul_monomial, mul_one]]
        exact Ideal.mul_mem_left _ _ (monomial_mem_pow_ideal a s i hi)
    · intro g
      refine ⟨Submodule.Quotient.mk (∑ b : B, monomial (toSupp b) (g b)), ?_⟩
      funext b0
      change coeff (toSupp b0) (∑ b : B, monomial (toSupp b) (g b)) = g b0
      rw [coeff_sum, Finset.sum_eq_single b0]
      · simp [coeff_monomial]
      · intro b _ hb
        rw [coeff_monomial, if_neg]
        intro heq
        apply hb
        funext i
        exact Fin.ext (congrArg (fun f => f i) heq)
      · intro h; exact (h (Finset.mem_univ b0)).elim
  have hcard : Fintype.card B = ∏ i : Fin n, (a i - 1) := by
    simp [B, Fintype.card_pi, Fintype.card_fin]
  rw [(LinearEquiv.ofBijective φQ hbij).finrank_eq, Module.finrank_pi, hcard]

private lemma finrank_d4 (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸ jacIdeal (d4Poly (k := k))) = 4 := by
  have h0 : pderiv 0 (d4Poly (k := k)) = C 3 * X 0 ^ 2 + X 1 ^ 2 := by
    unfold d4Poly
    simp [pderiv_pow, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      ← map_ofNat C]
  have h1 : pderiv 1 (d4Poly (k := k)) = C 2 * X 0 * X 1 := by
    unfold d4Poly
    simp [pderiv_pow, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      ← map_ofNat C]
    ring
  set I := jacIdeal (d4Poly (k := k))
  have hm0 : C (3 : k) * X 0 ^ 2 + X 1 ^ 2 ∈ I := h0 ▸ Ideal.subset_span ⟨0, rfl⟩
  have hm1 : X 0 * X 1 ∈ I := by
    have h2 : C (2 : k) * X 0 * X 1 ∈ I := h1 ▸ Ideal.subset_span ⟨1, rfl⟩
    have := Ideal.mul_mem_left _ (C ((2 : k)⁻¹)) h2
    have heq : (C (σ := Fin 2) ((2 : k)⁻¹)) * (C (2 : k) * X 0 * X 1) = X 0 * X 1 := by
      calc (C (σ := Fin 2) ((2 : k)⁻¹)) * (C (2 : k) * X 0 * X 1)
          = (C ((2 : k)⁻¹) * C (2 : k)) * (X 0 * X 1) := by ring
        _ = C ((2 : k)⁻¹ * (2 : k)) * (X 0 * X 1) := by rw [← map_mul]
        _ = 1 * (X 0 * X 1) := by rw [inv_mul_cancel₀ (by norm_num), map_one]
        _ = X 0 * X 1 := one_mul _
    exact heq ▸ this
  have hx0_3 : (X 0 : MvPolynomial (Fin 2) k) ^ 3 ∈ I := by
    have heq : (X 0 : MvPolynomial (Fin 2) k) ^ 3 =
        C ((3 : k)⁻¹) * (X 0 * (C 3 * X 0 ^ 2 + X 1 ^ 2) - X 1 * (X 0 * X 1)) := by
      calc (X 0 : MvPolynomial (Fin 2) k) ^ 3
          = 1 * X 0 ^ 3 := (one_mul _).symm
        _ = C ((3 : k)⁻¹ * (3 : k)) * X 0 ^ 3 := by rw [inv_mul_cancel₀ (by norm_num), map_one]
        _ = (C ((3 : k)⁻¹) * C (3 : k)) * X 0 ^ 3 := by rw [map_mul]
        _ = C ((3 : k)⁻¹) * (X 0 * (C 3 * X 0 ^ 2 + X 1 ^ 2) - X 1 * (X 0 * X 1)) := by ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1))
  have hx1_3 : (X 1 : MvPolynomial (Fin 2) k) ^ 3 ∈ I := by
    have heq : (X 1 : MvPolynomial (Fin 2) k) ^ 3 =
        X 1 * (C 3 * X 0 ^ 2 + X 1 ^ 2) - C 3 * X 0 * (X 0 * X 1) := by ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1)
  have hdeg3 : ∀ s : Fin 2 →₀ ℕ, 3 ≤ s 0 + s 1 → monomial s (1 : k) ∈ I := by
    intro s hs
    by_cases h0s : 1 ≤ s 0
    · by_cases h1s : 1 ≤ s 1
      · let t : Fin 2 →₀ ℕ := s - (Finsupp.single 0 1 + Finsupp.single 1 1)
        have hsum : t + (Finsupp.single 0 1 + Finsupp.single 1 1) = s := by
          ext j; fin_cases j <;> simp [t] <;> omega
        have heq : monomial s (1 : k) = monomial t 1 * (X 0 * X 1) := by
          rw [X, X, monomial_mul, monomial_mul, mul_one, mul_one, hsum]
        rw [heq]; exact Ideal.mul_mem_left _ _ hm1
      · have hs0 : 3 ≤ s 0 := by omega
        let t : Fin 2 →₀ ℕ := s - Finsupp.single 0 3
        have hsum : t + Finsupp.single 0 3 = s := by
          ext j; fin_cases j <;> simp [t] <;> omega
        have heq : monomial s (1 : k) = monomial t 1 * X 0 ^ 3 := by
          rw [X_pow_eq_monomial, monomial_mul, mul_one, hsum]
        rw [heq]; exact Ideal.mul_mem_left _ _ hx0_3
    · have hs1 : 3 ≤ s 1 := by omega
      let t : Fin 2 →₀ ℕ := s - Finsupp.single 1 3
      have hsum : t + Finsupp.single 1 3 = s := by
        ext j; fin_cases j <;> simp [t] <;> omega
      have heq : monomial s (1 : k) = monomial t 1 * X 1 ^ 3 := by
        rw [X_pow_eq_monomial, monomial_mul, mul_one, hsum]
      rw [heq]; exact Ideal.mul_mem_left _ _ hx1_3
  let s00 : Fin 2 →₀ ℕ := 0
  let s10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let s01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let s20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let s02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let φ : MvPolynomial (Fin 2) k →ₗ[k] (Fin 4 → k) :=
    { toFun := fun p => ![coeff s00 p, coeff s10 p, coeff s01 p, coeff s02 p - (3 : k)⁻¹ * coeff s20 p]
      map_add' := fun p q => by
        funext i; fin_cases i <;> simp [coeff_add] <;> ring
      map_smul' := fun c p => by
        funext i; fin_cases i <;> simp [coeff_smul] <;> ring }
  have hc_g0 : ∀ t : Fin 2 →₀ ℕ, coeff t (C (3 : k) * X 0 ^ 2 + X 1 ^ 2) =
      (if t 0 = 2 ∧ t 1 = 0 then (3 : k) else 0) + (if t 0 = 0 ∧ t 1 = 2 then 1 else 0) := by
    intro t
    rw [coeff_add, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial, coeff_monomial]
    congr 1 <;> (apply if_congr _ rfl rfl; rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [eq_comm])
  have hc_g1 : ∀ t : Fin 2 →₀ ℕ, coeff t ((X 0 : MvPolynomial (Fin 2) k) * X 1) =
      if t 0 = 1 ∧ t 1 = 1 then 1 else 0 := by
    intro t
    rw [X, X, monomial_mul, mul_one, coeff_monomial]
    apply if_congr _ rfl rfl
    rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [eq_comm]
  have hmem_ker : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    have hI_eq : I = Ideal.span {C (3 : k) * X 0 ^ 2 + X 1 ^ 2, X 0 * X 1} := by
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change pderiv 0 (d4Poly (k := k)) ∈ Ideal.span {C (3 : k) * X 0 ^ 2 + X 1 ^ 2, X 0 * X 1}
          rw [h0]
          exact Ideal.subset_span (Or.inl rfl)
        · change pderiv 1 (d4Poly (k := k)) ∈ Ideal.span {C (3 : k) * X 0 ^ 2 + X 1 ^ 2, X 0 * X 1}
          rw [h1, mul_assoc]
          exact Ideal.mul_mem_left _ (C (2 : k)) (Ideal.subset_span (Or.inr rfl))
      · apply Ideal.span_le.mpr
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact hm0
        · exact hm1
    rw [hI_eq, Ideal.mem_span_pair] at hp
    obtain ⟨r0, r1, rfl⟩ := hp
    have hcoeff_mul_deg2 : ∀ (r : MvPolynomial (Fin 2) k) (g : MvPolynomial (Fin 2) k)
        (s : Fin 2 →₀ ℕ), s 0 + s 1 ≤ 2 →
        (∀ t : Fin 2 →₀ ℕ, t 0 + t 1 < 2 → coeff t g = 0) →
        coeff s (r * g) = coeff 0 r * coeff s g := by
      intro r g s hs hg
      rw [coeff_mul]
      by_cases h2 : s 0 + s 1 = 2
      · rw [Finset.sum_eq_single (0, s)]
        · intro ⟨u, v⟩ huv hne
          have hsum : u + v = s := by simpa [Finset.mem_antidiagonal] using huv
          have h0u : u 0 + v 0 = s 0 := congrArg (fun f => f 0) hsum
          have h1u : u 1 + v 1 = s 1 := congrArg (fun f => f 1) hsum
          have hu_ne : u ≠ 0 := fun h0 => by
            subst h0; rw [zero_add] at hsum; subst hsum; exact hne rfl
          have hu_pos : 0 < u 0 + u 1 := by
            by_contra hc; push Not at hc
            apply hu_ne; ext j; fin_cases j <;> simp <;> omega
          rw [hg v (by omega), mul_zero]
        · intro h; exact (h (by simp [Finset.mem_antidiagonal])).elim
      · have hs1 : s 0 + s 1 < 2 := by omega
        rw [hg s hs1, mul_zero]
        apply Finset.sum_eq_zero
        rintro ⟨u, v⟩ huv
        have hsum : u + v = s := by simpa [Finset.mem_antidiagonal] using huv
        have h0u : u 0 + v 0 = s 0 := congrArg (fun f => f 0) hsum
        have h1u : u 1 + v 1 = s 1 := congrArg (fun f => f 1) hsum
        rw [hg v (by omega), mul_zero]
    have hg0_low : ∀ t : Fin 2 →₀ ℕ, t 0 + t 1 < 2 → coeff t (C (3 : k) * X 0 ^ 2 + X 1 ^ 2) = 0 := by
      intro t ht
      rw [coeff_add, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one,
        coeff_monomial, coeff_monomial]
      rw [if_neg (by intro e; have := congrArg (fun f => f 0) e; simp at this; omega),
          if_neg (by intro e; have := congrArg (fun f => f 1) e; simp at this; omega), add_zero]
    have hg1_low : ∀ t : Fin 2 →₀ ℕ, t 0 + t 1 < 2 → coeff t ((X 0 : MvPolynomial (Fin 2) k) * X 1) = 0 := by
      intro t ht
      rw [X, X, monomial_mul, mul_one, coeff_monomial]
      rw [if_neg (by intro e; have h0 := congrArg (fun f => f 0) e; have h1 := congrArg (fun f => f 1) e; simp at h0 h1; omega)]
    rw [map_add]
    have hmul0 : φ (r0 * (C 3 * X 0 ^ 2 + X 1 ^ 2)) = 0 := by
      funext j; fin_cases j
      · change coeff s00 _ = 0; rw [hcoeff_mul_deg2 r0 _ s00 (by simp [s00]) hg0_low, hc_g0]; simp [s00]
      · change coeff s10 _ = 0; rw [hcoeff_mul_deg2 r0 _ s10 (by simp [s10]) hg0_low, hc_g0]; simp [s10]
      · change coeff s01 _ = 0; rw [hcoeff_mul_deg2 r0 _ s01 (by simp [s01]) hg0_low, hc_g0]; simp [s01]
      · change coeff s02 _ - (3 : k)⁻¹ * coeff s20 _ = 0
        rw [hcoeff_mul_deg2 r0 _ s02 (by simp [s02]) hg0_low,
            hcoeff_mul_deg2 r0 _ s20 (by simp [s20]) hg0_low, hc_g0, hc_g0]
        simp only [s02, s20, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        norm_num
        field_simp [show (3 : k) ≠ 0 by norm_num]
        ring
    have hmul1 : φ (r1 * (X 0 * X 1)) = 0 := by
      funext j; fin_cases j
      · change coeff s00 _ = 0; rw [hcoeff_mul_deg2 r1 _ s00 (by simp [s00]) hg1_low, hc_g1]; simp [s00]
      · change coeff s10 _ = 0; rw [hcoeff_mul_deg2 r1 _ s10 (by simp [s10]) hg1_low, hc_g1]; simp [s10]
      · change coeff s01 _ = 0; rw [hcoeff_mul_deg2 r1 _ s01 (by simp [s01]) hg1_low, hc_g1]; simp [s01]
      · change coeff s02 _ - (3 : k)⁻¹ * coeff s20 _ = 0
        rw [hcoeff_mul_deg2 r1 _ s02 (by simp [s02]) hg1_low,
            hcoeff_mul_deg2 r1 _ s20 (by simp [s20]) hg1_low, hc_g1, hc_g1]
        simp [s02, s20]
    rw [hmul0, hmul1, add_zero]
  let φQ : (MvPolynomial (Fin 2) k ⧸ I) →ₗ[k] (Fin 4 → k) :=
    Submodule.liftQ (I.restrictScalars k) φ fun p hp => by change φ p = 0; exact hmem_ker p hp
  have hbij : Function.Bijective φQ := by
    constructor
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← sub_eq_zero] at hxy ⊢
      have hdiff : φ (p - q) = 0 := by
        have h1 : φQ (Submodule.Quotient.mk (p - q)) = 0 := by
          rw [Submodule.Quotient.mk_sub, map_sub]
          exact hxy
        exact h1
      have h00 : coeff s00 (p - q) = 0 := by simpa [φ] using congrFun hdiff 0
      have h10 : coeff s10 (p - q) = 0 := by simpa [φ] using congrFun hdiff 1
      have h01 : coeff s01 (p - q) = 0 := by simpa [φ] using congrFun hdiff 2
      have h20 : coeff s02 (p - q) = (3 : k)⁻¹ * coeff s20 (p - q) := by
        have := congrFun hdiff 3
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
        linear_combination this
      change Submodule.Quotient.mk (p - q) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change p - q ∈ I
      have hrep : p - q =
          C ((3 : k)⁻¹ * coeff s20 (p - q)) * (C 3 * X 0 ^ 2 + X 1 ^ 2) +
          C (coeff (s10 + s01) (p - q)) * (X 0 * X 1) +
          ∑ s ∈ (p - q).support.filter (fun s => 3 ≤ s 0 + s 1), monomial s (coeff s (p - q)) := by
        conv_lhs => rw [show p - q = ∑ s ∈ (p - q).support, monomial s (coeff s (p - q)) from as_sum _]
        -- Compare coefficients on every monomial `t`!
        ext t
        rw [coeff_sum, coeff_add, coeff_add, coeff_sum]
        have hsum_deg : ∀ (P : (Fin 2 →₀ ℕ) → Prop) [DecidablePred P],
            (∑ s ∈ (p - q).support.filter P, coeff t (monomial s (coeff s (p - q)))) =
            if P t then coeff t (p - q) else 0 := by
          intro P _
          by_cases ht : P t
          · rw [if_pos ht]
            by_cases hmem : t ∈ (p - q).support
            · rw [Finset.sum_eq_single t]
              · simp [coeff_monomial]
              · intro s _ hst; simp [coeff_monomial, hst]
              · intro h; exact (h (Finset.mem_filter.mpr ⟨hmem, ht⟩)).elim
            · rw [Finset.sum_eq_zero]
              · exact (notMem_support_iff.mp hmem).symm
              · intro s hs; have hst : s ≠ t := fun e => hmem (e ▸ (Finset.mem_filter.mp hs).1)
                simp [coeff_monomial, hst]
          · rw [if_neg ht]
            apply Finset.sum_eq_zero; intro s hs
            have hst : s ≠ t := fun e => ht (e ▸ (Finset.mem_filter.mp hs).2)
            simp [coeff_monomial, hst]
        rw [hsum_deg (fun s => 3 ≤ s 0 + s 1)]
        have hL : ∑ s ∈ (p - q).support, coeff t (monomial s (coeff s (p - q))) = coeff t (p - q) := by
          rw [← coeff_sum, ← as_sum]
        rw [hL]
        by_cases h3 : 3 ≤ t 0 + t 1
        · rw [if_pos h3, coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
        · rw [if_neg h3, add_zero]
          have hcases : t = s00 ∨ t = s10 ∨ t = s01 ∨ t = s20 ∨ t = s02 ∨ t = s10 + s01 := by
            have ht0 : t 0 ≤ 2 := by omega
            have ht1 : t 1 ≤ 2 := by omega
            interval_cases h0t : t 0 <;> interval_cases h1t : t 1
            · left; ext j; fin_cases j <;> simp [s00, h0t, h1t]
            · right; right; left; ext j; fin_cases j <;> simp [s01, h0t, h1t]
            · right; right; right; right; left; ext j; fin_cases j <;> simp [s02, h0t, h1t]
            · right; left; ext j; fin_cases j <;> simp [s10, h0t, h1t]
            · right; right; right; right; right; ext j; fin_cases j <;> simp [s10, s01, h0t, h1t]
            · omega
            · right; right; right; left; ext j; fin_cases j <;> simp [s20, h0t, h1t]
            · omega
            · omega
          have h3ne : (3 : k) ≠ 0 := by norm_num
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [h00, coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]; simp [s00]
          · rw [h10, coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]; simp [s10]
          · rw [h01, coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]; simp [s01]
          · rw [coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]
            simp only [s20, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            norm_num; field_simp [h3ne]
          · rw [h20, coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]
            simp only [s02, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            norm_num
          · rw [coeff_C_mul, coeff_C_mul, hc_g0, hc_g1]
            simp [s10, s01]
      rw [hrep]
      apply Ideal.add_mem
      · apply Ideal.add_mem
        · exact Ideal.mul_mem_left _ _ hm0
        · exact Ideal.mul_mem_left _ _ hm1
      · apply Ideal.sum_mem
        intro s hs
        rw [show monomial s (coeff s (p - q)) = C (coeff s (p - q)) * monomial s 1 by rw [C_mul_monomial, mul_one]]
        exact Ideal.mul_mem_left _ _ (hdeg3 s (Finset.mem_filter.mp hs).2)
    · intro g
      refine ⟨Submodule.Quotient.mk (C (g 0) + C (g 1) * X 0 + C (g 2) * X 1 + C (g 3) * X 1 ^ 2), ?_⟩
      change φ (C (g 0) + C (g 1) * X 0 + C (g 2) * X 1 + C (g 3) * X 1 ^ 2) = g
      have hcf : ∀ t : Fin 2 →₀ ℕ,
          coeff t (C (g 0) + C (g 1) * X 0 + C (g 2) * X 1 + C (g 3) * X 1 ^ 2) =
          (if t = s00 then g 0 else 0) + (if t = s10 then g 1 else 0) +
          (if t = s01 then g 2 else 0) + (if t = s02 then g 3 else 0) := by
        intro t
        have hx1sq : coeff t ((X 1 : MvPolynomial (Fin 2) k) ^ 2) =
            if t = Finsupp.single 1 2 then 1 else 0 := by
          rw [X_pow_eq_monomial, coeff_monomial]; by_cases h : t = Finsupp.single 1 2 <;> simp [h, eq_comm]
        rw [coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hx1sq]
        simp only [coeff_C, X, coeff_monomial, s00, s10, s01, s02]
        have h1 : (if 0 = t then g 0 else 0) = if t = 0 then g 0 else 0 := by simp [eq_comm]
        have h2 : g 1 * (if Finsupp.single 0 1 = t then 1 else 0) =
            if t = Finsupp.single 0 1 then g 1 else 0 := by by_cases h : t = Finsupp.single 0 1 <;> simp [h, eq_comm]
        have h3 : g 2 * (if Finsupp.single 1 1 = t then 1 else 0) =
            if t = Finsupp.single 1 1 then g 2 else 0 := by by_cases h : t = Finsupp.single 1 1 <;> simp [h, eq_comm]
        have h4 : g 3 * (if t = Finsupp.single 1 2 then 1 else 0) =
            if t = Finsupp.single 1 2 then g 3 else 0 := by by_cases h : t = Finsupp.single 1 2 <;> simp [h]
        rw [h1, h2, h3, h4]
      funext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, hcf]
        simp [s00, s10, s01, s02, Finsupp.ext_iff, Fin.forall_fin_two]
      · simp only [Fin.mk_one, Fin.isValue, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.head_cons, hcf]
        simp [s00, s10, s01, s02, Finsupp.ext_iff, Fin.forall_fin_two]
      · simp only [Fin.reduceFinMk, Fin.isValue, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hcf]
        simp [s00, s10, s01, s02, Finsupp.ext_iff, Fin.forall_fin_two]
      · simp only [Fin.reduceFinMk, Fin.isValue, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hcf]
        simp [s00, s10, s01, s20, s02, Finsupp.ext_iff, Fin.forall_fin_two]
  rw [(LinearEquiv.ofBijective φQ hbij).finrank_eq, Module.finrank_fin_fun]

end OMA.P_mo_335235

open OMA.P_mo_335235 OMA.S_mo_335235 in
theorem OMA.solution : type_of% @OMA.S_mo_335235.main := by
  refine ⟨fun k _ _ n a ha => jac_brieskorn_eq a ha,
    fun k _ _ n a ha => finrank_brieskorn a ha,
    fun k _ _ m hm => ?_,
    fun k _ _ => finrank_d4 k,
    fun k _ _ => ⟨?_, ?_, ?_⟩⟩
  · have h := finrank_brieskorn (k := k) ![m + 1, 2] (fun i => by fin_cases i <;> simp <;> omega)
    simpa [Fin.prod_univ_two] using h
  · have h := finrank_brieskorn (k := k) ![3, 4] (fun i => by fin_cases i <;> norm_num)
    simpa [Fin.prod_univ_two] using h
  · have h := finrank_brieskorn (k := k) ![3, 5] (fun i => by fin_cases i <;> norm_num)
    simpa [Fin.prod_univ_two] using h
  · have h := finrank_brieskorn (k := k) ![2, 3, 5] (fun i => by fin_cases i <;> norm_num)
    simpa [Fin.prod_univ_three] using h
