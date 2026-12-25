import OMAStatements.S_mo_478726

open OMA.S_mo_478726

namespace OMA.P478726

open LaurentPolynomial

/-- Evaluation at zero of the double sum only sees the diagonal. -/
theorem diag {I : Type} [DecidableEq I] (s : Finset I) (G : I → I → Polynomial ℤ)
    (hG : ∀ a b, (G a b).coeff 0 = if a = b then 1 else 0) (F : I → Polynomial ℤ) :
    (∑ a ∈ s, ∑ b ∈ s, F a * (F b * G a b)).eval 0 = ∑ a ∈ s, (F a).eval 0 * (F a).eval 0 := by
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Polynomial.eval_finsetSum]
  have e : ∀ b ∈ s, (F a * (F b * G a b)).eval 0 =
      if a = b then (F a).eval 0 * (F b).eval 0 else 0 := by
    intro b _
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero (G a b), hG a b]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos ha]

/-- If the double sum is divisible by the power 2 N of the variable, every entry is divisible by the power N. -/
theorem descent {I : Type} [DecidableEq I] (s : Finset I) (G : I → I → Polynomial ℤ)
    (hG : ∀ a b, (G a b).coeff 0 = if a = b then 1 else 0) :
    ∀ (N : ℕ) (F : I → Polynomial ℤ) (H : Polynomial ℤ),
      ∑ a ∈ s, ∑ b ∈ s, F a * (F b * G a b) = Polynomial.X ^ (2 * N) * H →
      ∀ a ∈ s, Polynomial.X ^ N ∣ F a := by
  intro N
  induction N with
  | zero =>
    intro F H _ a _
    rw [pow_zero]
    exact one_dvd _
  | succ N ih =>
    intro F H h
    have h0 : ∑ a ∈ s, (F a).eval 0 * (F a).eval 0 = 0 := by
      rw [← diag s G hG F, h, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (show 2 * (N + 1) ≠ 0 by omega), zero_mul]
    have h1 : ∀ a ∈ s, (F a).eval 0 = 0 := fun a ha =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg _)).1 h0 a ha)
    obtain ⟨F', hF'⟩ : ∃ F' : I → Polynomial ℤ, ∀ a ∈ s, F a = Polynomial.X * F' a := by
      refine ⟨fun a => (F a).divX, fun a ha => ?_⟩
      have e := Polynomial.divX_mul_X_add (F a)
      rw [Polynomial.coeff_zero_eq_eval_zero, h1 a ha, map_zero, add_zero] at e
      exact e.symm.trans (mul_comm _ _)
    have h2 : Polynomial.X ^ 2 * ∑ a ∈ s, ∑ b ∈ s, F' a * (F' b * G a b) =
        Polynomial.X ^ 2 * (Polynomial.X ^ (2 * N) * H) := by
      have e2 : (Polynomial.X : Polynomial ℤ) ^ 2 * (Polynomial.X ^ (2 * N) * H) =
          Polynomial.X ^ (2 * (N + 1)) * H := by
        ring
      rw [e2, ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [hF' a ha, hF' b hb]
      ring
    have h3 := ih F' H (mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) h2)
    intro a ha
    rw [hF' a ha, pow_succ']
    exact mul_dvd_mul_left _ (h3 a ha)

/-- A polynomial that is fixed by the involution is constant. -/
theorem const_of_bar (E : Polynomial ℤ)
    (h : invert (Polynomial.toLaurent E) = Polynomial.toLaurent E) :
    E = Polynomial.C (E.eval 0) := by
  by_cases hE : E = 0
  · rw [hE]
    simp
  · have h1 := toLaurent_reverse E
    rw [h, ← Polynomial.toLaurent_X_pow, ← map_mul] at h1
    have h2 : E.reverse = E * Polynomial.X ^ E.natDegree := Polynomial.toLaurent_injective h1
    have h3 := Polynomial.reverse_natDegree_le E
    rw [h2, Polynomial.natDegree_mul_X_pow _ hE] at h3
    have h4 : E.natDegree = 0 := by omega
    have h5 := Polynomial.eq_C_of_natDegree_eq_zero h4
    rw [Polynomial.coeff_zero_eq_eval_zero] at h5
    exact h5

/-- Integers whose squares sum to one: exactly one of them is not zero, and it is a sign. -/
theorem int_unit_vector {I : Type} [DecidableEq I] (s : Finset I) (c : I → ℤ)
    (h : ∑ a ∈ s, c a * c a = 1) :
    ∃ a ∈ s, (c a = 1 ∨ c a = -1) ∧ ∀ b ∈ s, b ≠ a → c b = 0 := by
  have hex : ∃ a ∈ s, c a ≠ 0 := by
    by_contra hno
    have hno' : ∀ a ∈ s, c a = 0 := fun a ha => by
      by_contra hc
      exact hno ⟨a, ha, hc⟩
    have h0 : ∑ a ∈ s, c a * c a = 0 := Finset.sum_eq_zero (fun a ha => by rw [hno' a ha, mul_zero])
    linarith
  obtain ⟨a, ha, hca⟩ := hex
  have hsplit : c a * c a + ∑ x ∈ s.erase a, c x * c x = ∑ x ∈ s, c x * c x :=
    Finset.add_sum_erase s (fun a => c a * c a) ha
  have hnn : 0 ≤ ∑ x ∈ s.erase a, c x * c x := Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
  have hge : 1 ≤ c a * c a := by
    rcases lt_or_gt_of_ne hca with h1 | h1
    · nlinarith [mul_self_nonneg (c a + 1)]
    · nlinarith [mul_self_nonneg (c a - 1)]
  have hR : ∑ x ∈ s.erase a, c x * c x = 0 := by linarith
  have hca2 : c a * c a = 1 := by linarith
  refine ⟨a, ha, ?_, ?_⟩
  · have h5 : (c a - 1) * (c a + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · left
      omega
    · right
      omega
  · intro b hb hba
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg _)).1 hR b
      (Finset.mem_erase.2 ⟨hba, hb⟩)
    exact mul_self_eq_zero.1 h7

/-- The pairing of two sums is the double sum of the pairings. -/
theorem pair_sum {M I : Type} [AddCommGroup M] (pair : M →+ M →+ ℤ[T;T⁻¹]) (s : Finset I)
    (f g : I → M) :
    pair (∑ a ∈ s, f a) (∑ b ∈ s, g b) = ∑ a ∈ s, ∑ b ∈ s, pair (f a) (g b) := by
  rw [map_sum pair f s, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl (fun a _ => map_sum (pair (f a)) g s)

/-- The involution acts on coordinates by the involution of the ring. -/
theorem repr_bar {M I : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [DecidableEq I]
    (β : M →+ M) (C : Module.Basis I ℤ[T;T⁻¹] M)
    (hβ : ∀ (p : ℤ[T;T⁻¹]) (x : M), β (p • x) = invert p • β x) (hC1 : ∀ a, β (C a) = C a)
    (l : I →₀ ℤ[T;T⁻¹]) (a : I) : C.repr (β (C.repr.symm l)) a = invert (l a) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg, map_add]
  | single b p =>
    rw [Module.Basis.repr_symm_single, hβ, hC1, map_smul, Module.Basis.repr_self]
    by_cases hba : b = a
    · subst hba
      simp
    · simp [hba]

theorem forward {M I : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [DecidableEq I]
    (β : M →+ M) (pair : M →+ M →+ ℤ[T;T⁻¹]) (τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
    (C : Module.Basis I ℤ[T;T⁻¹] M)
    (hβ : ∀ (p : ℤ[T;T⁻¹]) (x : M), β (p • x) = invert p • β x)
    (h1 : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair (p • x) y = p * pair x y)
    (hτ : (∀ p, τ p = p) ∨ (∀ p, τ p = invert p))
    (h2 : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair x (p • y) = τ p * pair x y)
    (hC1 : ∀ a, β (C a) = C a)
    (hC2 : ∀ a b, InShift (if a = b then 1 else 0) (pair (C a) (C b)))
    (ξ : M) (hξ1 : β ξ = ξ) (hξ2 : InShift 1 (pair ξ ξ)) : ∃ a, ξ = C a ∨ ξ = -C a := by
  obtain ⟨l, hl⟩ : ∃ l : I →₀ ℤ[T;T⁻¹], l = C.repr ξ := ⟨_, rfl⟩
  have hsum : ∑ a ∈ l.support, l a • C a = ξ := by
    have e := C.linearCombination_repr ξ
    rw [← hl, Finsupp.linearCombination_apply] at e
    exact e
  have hinv : ∀ a, invert (l a) = l a := by
    intro a
    have e := repr_bar β C hβ hC1 (C.repr ξ) a
    rw [LinearEquiv.symm_apply_apply, hξ1, ← hl] at e
    exact e.symm
  have hτl : ∀ b, τ (l b) = l b := by
    intro b
    rcases hτ with h | h
    · exact h _
    · rw [h, hinv]
  have expand : pair ξ ξ = ∑ a ∈ l.support, ∑ b ∈ l.support, l a * (l b * pair (C a) (C b)) := by
    have e1 : pair ξ ξ = pair (∑ a ∈ l.support, l a • C a) (∑ b ∈ l.support, l b • C b) := by
      rw [hsum]
    have e2 := pair_sum pair l.support (fun a => l a • C a) (fun b => l b • C b)
    have e3 : ∀ a b : I, pair (l a • C a) (l b • C b) = l a * (l b * pair (C a) (C b)) := by
      intro a b
      rw [h1, h2, hτl]
    exact e1.trans (e2.trans
      (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => e3 a b))))
  have hC2' : ∀ a b, ∃ G : Polynomial ℤ, Polynomial.toLaurent G = pair (C a) (C b) ∧
      G.coeff 0 = if a = b then 1 else 0 := hC2
  choose G hG1 hG2 using hC2'
  obtain ⟨H, hH1, hH2⟩ := hξ2
  have key : ∀ (N : ℕ) (F : I → Polynomial ℤ),
      (∀ a ∈ l.support, Polynomial.toLaurent (F a) = l a * T (N : ℤ)) →
      ∑ a ∈ l.support, ∑ b ∈ l.support, F a * (F b * G a b) = Polynomial.X ^ (2 * N) * H := by
    intro N F hF
    apply Polynomial.toLaurent_injective
    have eT : (T ((2 * N : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T (N : ℤ) * T (N : ℤ) := by
      rw [← T_add]
      congr 1
      push_cast
      ring
    rw [map_mul, Polynomial.toLaurent_X_pow, hH1, expand, eT, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [map_mul, map_mul, hF a ha, hF b hb, hG1]
    ring
  have hex : ∀ a, ∃ (n : ℕ) (f : Polynomial ℤ), Polynomial.toLaurent f = l a * T (n : ℤ) :=
    fun a => exists_T_pow (l a)
  choose n f hf using hex
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a ∈ l.support, n a ≤ N :=
    ⟨l.support.sup n, fun a ha => Finset.le_sup ha⟩
  obtain ⟨F, hF⟩ : ∃ F : I → Polynomial ℤ,
      ∀ a ∈ l.support, Polynomial.toLaurent (F a) = l a * T (N : ℤ) := by
    refine ⟨fun a => f a * Polynomial.X ^ (N - n a), fun a ha => ?_⟩
    have e : ((n a : ℤ) + ((N - n a : ℕ) : ℤ)) = (N : ℤ) := by
      have := hN a ha
      omega
    show Polynomial.toLaurent (f a * Polynomial.X ^ (N - n a)) = l a * T (N : ℤ)
    rw [map_mul, Polynomial.toLaurent_X_pow, hf a, mul_T_assoc, e]
  have hdvd : ∀ a ∈ l.support, ∃ c, F a = Polynomial.X ^ N * c :=
    descent l.support G hG2 N F H (key N F hF)
  choose! E hE using hdvd
  have hlE : ∀ a ∈ l.support, l a = Polynomial.toLaurent (E a) := by
    intro a ha
    have e1 : l a * T (N : ℤ) = Polynomial.toLaurent (E a) * T (N : ℤ) := by
      rw [← hF a ha, hE a ha, map_mul, Polynomial.toLaurent_X_pow]
      exact mul_comm _ _
    have e0 : ((N : ℤ) + -(N : ℤ)) = 0 := by omega
    have e2 := congrArg (fun z : ℤ[T;T⁻¹] => z * T (-(N : ℤ))) e1
    simp only [mul_T_assoc, e0, T_zero, mul_one] at e2
    exact e2
  have hconst : ∀ a ∈ l.support, E a = Polynomial.C ((E a).eval 0) := by
    intro a ha
    apply const_of_bar
    rw [← hlE a ha]
    exact hinv a
  have hsq : ∑ a ∈ l.support, (E a).eval 0 * (E a).eval 0 = 1 := by
    have k0 := key 0 E (fun a ha => by rw [← hlE a ha]; simp)
    have k1 := congrArg (Polynomial.eval 0) k0
    rw [diag l.support G hG2 E] at k1
    rw [k1, Nat.mul_zero, pow_zero, one_mul, ← Polynomial.coeff_zero_eq_eval_zero, hH2]
  obtain ⟨a0, ha0, hpm, hz⟩ := int_unit_vector l.support (fun a => (E a).eval 0) hsq
  have hl0 : ∀ b ∈ l.support, b ≠ a0 → l b = 0 := by
    intro b hb hne
    have e : (E b).eval 0 = 0 := hz b hb hne
    rw [hlE b hb, hconst b hb, e]
    simp
  have hξ : ξ = l a0 • C a0 := by
    rw [← hsum]
    exact Finset.sum_eq_single_of_mem a0 ha0 (fun b hb hne => by rw [hl0 b hb hne, zero_smul])
  have hla0 : l a0 = Polynomial.toLaurent (Polynomial.C ((E a0).eval 0)) := by
    rw [← hconst a0 ha0]
    exact hlE a0 ha0
  refine ⟨a0, ?_⟩
  rcases hpm with h | h
  · left
    have h' : (E a0).eval 0 = 1 := h
    rw [hξ, hla0, h']
    simp
  · right
    have h' : (E a0).eval 0 = -1 := h
    rw [hξ, hla0, h']
    simp

end OMA.P478726

theorem OMA.solution : type_of% @OMA.S_mo_478726.main := by
  intro M I _ _ _ β pair τ C hβ h1 hτ h2 hC1 hC2
  have main1 : ∀ ξ : M, (β ξ = ξ ∧ InShift 1 (pair ξ ξ)) ↔ ∃ a, ξ = C a ∨ ξ = -C a := by
    intro ξ
    constructor
    · rintro ⟨hξ1, hξ2⟩
      exact OMA.P478726.forward β pair τ C hβ h1 hτ h2 hC1 hC2 ξ hξ1 hξ2
    · rintro ⟨a, rfl | rfl⟩
      · have e := hC2 a a
        rw [if_pos rfl] at e
        exact ⟨hC1 a, e⟩
      · have e := hC2 a a
        rw [if_pos rfl] at e
        have e3 : pair (-C a) (-C a) = pair (C a) (C a) := by
          rw [map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg]
        refine ⟨by rw [map_neg, hC1 a], ?_⟩
        rw [e3]
        exact e
  refine ⟨main1, ?_⟩
  intro J _ D hD1 hD2 b
  have e := hD2 b b
  rw [if_pos rfl] at e
  exact (main1 (D b)).1 ⟨hD1 b, e⟩
