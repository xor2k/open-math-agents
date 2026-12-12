import OMAStatements.S_mo_485444
import Mathlib

open OMA.S_mo_485444 Polynomial

namespace CyclicGreenProof

variable {K : Type*} [Field K]

private lemma eval_two (n : ℕ) :
    (chebyshevU K n).eval 2 = (n : K) + 1 := by
  match n with
  | 0 => simp [chebyshevU]
  | 1 => norm_num [chebyshevU]
  | n + 2 =>
    rw [chebyshevU, eval_sub, eval_mul, eval_X, eval_two (n + 1), eval_two n]
    push_cast
    ring

private lemma degree_ne (n : ℕ) :
    (chebyshevU K n).natDegree = n ∧ chebyshevU K n ≠ 0 := by
  match n with
  | 0 => simp [chebyshevU]
  | 1 => simp [chebyshevU]
  | n + 2 =>
    have h := degree_ne (n + 1)
    have h' := (degree_ne n).1
    have hm : (X * chebyshevU K (n + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul h.2, h.1]
    have hd : (chebyshevU K (n + 2)).natDegree = n + 2 := by
      rw [chebyshevU, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt, hm]
      rw [natDegree_neg, h', hm]
      omega
    refine ⟨hd, ?_⟩
    intro hz
    rw [hz, natDegree_zero] at hd
    omega

private lemma derivative_pair (n : ℕ) :
    (X ^ 2 - 4) * derivative (chebyshevU K n) =
      -((n : Polynomial K) + 2) * X * chebyshevU K n +
        2 * ((n : Polynomial K) + 1) * chebyshevU K (n + 1) ∧
    (X ^ 2 - 4) * derivative (chebyshevU K (n + 1)) =
      ((n : Polynomial K) + 1) * X * chebyshevU K (n + 1) -
        2 * ((n : Polynomial K) + 2) * chebyshevU K n := by
  induction n with
  | zero =>
    constructor <;> simp [chebyshevU]
    ring
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [Nat.cast_add, Nat.cast_one, show chebyshevU K (n + 2) =
      X * chebyshevU K (n + 1) - chebyshevU K n from rfl]
    change
      (X ^ 2 - 4) * derivative (chebyshevU K (n + 1)) =
        -((n : Polynomial K) + 1 + 2) * X * chebyshevU K (n + 1) +
        2 * ((n : Polynomial K) + 1 + 1) *
          (X * chebyshevU K (n + 1) - chebyshevU K n) ∧
      (X ^ 2 - 4) * derivative (X * chebyshevU K (n + 1) - chebyshevU K n) =
        ((n : Polynomial K) + 1 + 1) * X *
          (X * chebyshevU K (n + 1) - chebyshevU K n) -
        2 * ((n : Polynomial K) + 1 + 2) * chebyshevU K (n + 1)
    constructor
    · linear_combination h₂
    · simp only [derivative_sub, derivative_mul, derivative_X, one_mul]
      linear_combination X * h₂ - h₁

private lemma no_adjacent_roots (x : K) (n : ℕ) :
    (chebyshevU K n).eval x = 0 →
    (chebyshevU K (n + 1)).eval x ≠ 0 := by
  induction n with
  | zero => simp [chebyshevU]
  | succ n ih =>
    intro h h'
    change (chebyshevU K (n + 2)).eval x = 0 at h'
    rw [chebyshevU, eval_sub, eval_mul, eval_X, h, mul_zero, zero_sub, neg_eq_zero] at h'
    exact ih h' h

private lemma derivative_nonzero [CharZero K] (x : K) (n : ℕ)
    (h : (chebyshevU K n).eval x = 0) : (chebyshevU K n).derivative.eval x ≠ 0 := by
  intro hd
  have he := congrArg (eval x) (derivative_pair (K := K) n).1
  simp only [eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul, eval_add, eval_neg,
    eval_natCast, eval_one, h, hd, mul_zero, zero_add] at he
  have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact no_adjacent_roots x n h ((mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) hn))

private lemma roots_nodup [CharZero K] (n : ℕ) : (chebyshevU K n).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_eq_one.mpr
  intro x hx
  have hd := derivative_nonzero x n (isRoot_of_mem_roots hx)
  have hm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity (chebyshevU K n) x
  rw [rootMultiplicity_eq_zero hd] at hm
  have hc := Multiset.count_pos.mpr hx
  rw [count_roots] at hc ⊢
  omega

private lemma quotient_relation (p : ℕ) :
    Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)
      ((X - 2) * chebyshevU K (p - 1)) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

private lemma adjacent_product (p r : ℕ) (hr : 2 ≤ r) :
    cyclicIndec K p 2 * cyclicIndec K p r =
      cyclicIndec K p (r - 1) + cyclicIndec K p (r + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  simp only [cyclicIndec, ← map_mul, ← map_add]
  apply congrArg (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p))
  change X * chebyshevU K (n + 1) =
    chebyshevU K n + (X * chebyshevU K (n + 1) - chebyshevU K n)
  ring

private lemma projective_product (p r : ℕ) (hr : 1 ≤ r) :
    cyclicIndec K p r * cyclicIndec K p p = (r : K) • cyclicIndec K p p := by
  simp only [cyclicIndec, ← map_mul, ← map_smul, smul_eq_C_mul]
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := chebyshevU K (r - 1)) (a := (2 : K))
  have hr' : ((r - 1 : ℕ) : K) + 1 = (r : K) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : K)) (Nat.sub_add_cancel hr)
  rw [eval_two, hr', show C (2 : K) = 2 from map_ofNat C 2] at hq
  rw [hq, mul_right_comm (X - 2) q, map_mul, quotient_relation, zero_mul]

private lemma species_comp (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) :
    t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)) =
      aeval (t (cyclicIndec K p 2)) := by
  apply Polynomial.algHom_ext
  rw [aeval_X]
  rfl

private lemma species_eval (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) (r : ℕ) :
    t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) := by
  change (t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p))) _ = _
  rw [species_comp, coe_aeval_eq_eval]

private lemma species_relation (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) :
    (t (cyclicIndec K p 2) - 2) *
      (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 := by
  have h : (t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)))
      ((X - 2) * chebyshevU K (p - 1)) = 0 :=
    (congrArg t (quotient_relation p)).trans (map_zero t)
  rw [species_comp] at h
  simpa only [coe_aeval_eq_eval, eval_mul, eval_sub, eval_X, eval_ofNat] using h

private noncomputable def rootSpecies (p : ℕ) (a : K)
    (ha : (chebyshevU K (p - 1)).eval a = 0) : cyclicGreenRing K p →ₐ[K] K :=
  Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (aeval a) (by
    intro f hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp only [coe_aeval_eq_eval, eval_mul, ha, mul_zero, zero_mul])

private lemma rootSpecies_at_two (p : ℕ) (a : K)
    (ha : (chebyshevU K (p - 1)).eval a = 0) :
    rootSpecies p a ha (cyclicIndec K p 2) = a := by
  change aeval a (X : Polynomial K) = a
  exact aeval_X a

private lemma indec_one (p : ℕ) : cyclicIndec K p 1 = 1 := by
  simp [cyclicIndec, chebyshevU]

end CyclicGreenProof

open CyclicGreenProof

theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  intro K _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ t
    constructor
    · intro T τT E h
      rw [map_sub, map_add, sub_eq_zero] at h
      exact h.symm
    · intro P hP Ω Ωk d hΩ hd
      have hperiod : t Ωk ^ d = 1 := by
        simpa only [map_sub, map_pow, map_one, sub_eq_zero] using hP _ hd
      have hstep (M : A) : t (Ω M) = t Ωk * t M := by
        simpa only [map_sub, map_mul, sub_eq_zero] using hP _ (hΩ M)
      have hiter (n : ℕ) (M : A) : t (Ω^[n] M) = t Ωk ^ n * t M := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', hstep, ih, pow_succ', mul_assoc]
      exact ⟨hperiod, hiter, fun M => by rw [hiter, hperiod, one_mul]⟩
  · intro p _
    exact ⟨fun r hr _ => adjacent_product p r hr,
      fun r hr _ => projective_product p r hr⟩
  · intro p _
    constructor
    · intro t
      refine ⟨fun r _ => species_eval p t r, ?_⟩
      rcases mul_eq_zero.mp (species_relation p t) with h | h
      · have ht := sub_eq_zero.mp h
        left
        refine ⟨ht, ?_, ?_⟩
        · intro r hr _
          rw [species_eval, ht, eval_two]
          exact_mod_cast (show r - 1 + 1 = r by omega)
        · simp only [map_sub, map_add, indec_one, map_one, ht]
          ring
      · right
        refine ⟨h, (species_eval p t p).trans h, ?_⟩
        intro hz
        have ht : t (cyclicIndec K p 2) = 2 := by
          rw [map_sub, map_add, indec_one, map_one, sub_eq_zero] at hz
          simpa only [one_add_one_eq_two] using hz.symm
        rw [ht, eval_two] at h
        have hn : (p - 1 + 1 : ℕ) ≠ 0 := by omega
        exact hn (by exact_mod_cast h)
    · intro a ha
      refine ⟨rootSpecies p a ha, rootSpecies_at_two p a ha, ?_⟩
      intro t ht
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change t (cyclicIndec K p 2) = rootSpecies p a ha (cyclicIndec K p 2)
      exact ht.trans (rootSpecies_at_two p a ha).symm
  · intro p hp
    classical
    let S := (chebyshevU K (p - 1)).roots.toFinset
    have hc : S.card = p - 1 := by
      change ((chebyshevU K (p - 1)).roots.toFinset).card = _
      rw [Multiset.toFinset_card_of_nodup (roots_nodup _),
        IsAlgClosed.card_roots_eq_natDegree, (degree_ne _).1]
    have hm (a : K) : a ∈ S ↔ (chebyshevU K (p - 1)).eval a = 0 := by
      change a ∈ (chebyshevU K (p - 1)).roots.toFinset ↔ _
      rw [Multiset.mem_toFinset, mem_roots (degree_ne _).2]
      rfl
    refine ⟨⟨S, hc, hm⟩, ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < S.card by omega)
    let t₁ := rootSpecies p a ((hm a).mp ha)
    let t₂ := rootSpecies p b ((hm b).mp hb)
    have h₁ : t₁ (cyclicIndec K p 2) = a := rootSpecies_at_two _ _ _
    have h₂ : t₂ (cyclicIndec K p 2) = b := rootSpecies_at_two _ _ _
    have hz₁ : t₁ (cyclicIndec K p p) = 0 := by rw [species_eval, h₁, (hm a).mp ha]
    have hz₂ : t₂ (cyclicIndec K p p) = 0 := by rw [species_eval, h₂, (hm b).mp hb]
    refine ⟨t₁, t₂, ?_, hz₁, ?_⟩
    · apply AlgHom.eqOn_adjoin_iff.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hz₁.trans hz₂.symm
    · simpa only [h₁, h₂] using hab
