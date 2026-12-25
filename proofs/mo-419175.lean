import OMAStatements.S_mo_419175

/-!
# Pushforward of the top self-intersection of the exceptional divisor of a blow-up of an SNC stratum

Source: https://mathoverflow.net/questions/419175
Credit: @Kay0k1

Mechanism for the second question (pushforward of powers of exceptional divisors). Let
T = D_1 cap ... cap D_r be a stratum of an SNC divisor and f : Y -> X the blow-up of T with
exceptional divisor E. The proper transforms f^*D_i - E have empty common intersection, so
prod_i (f^*D_i - E) = 0 in the cohomology ring of Y; together with the projection formula,
f_*(1) = 1 and f_*(E^j) = 0 for 0 < j < r (dimension reasons) this forces
f_*(E^r) = (-1)^(r-1) D_1 ... D_r = (-1)^(r-1) [T].
Proved (abstract ring model): A is a commutative ring (cohomology of X), R an A-algebra
(cohomology of Y, via f^*), phi : R -> A an A-linear map (the pushforward; A-linearity is the
projection formula). If phi(1) = 1, phi(E^j) = 0 for 0 < j < r and prod_{i in s} (d_i - E) = 0
with r = |s| > 0, then phi(E^r) = (-1)^(r+1) prod_{i in s} d_i.
Scope and caveat (partial fit): one blow-up step and the first nonvanishing power only. The
higher powers (Segre classes of the normal bundle, complete symmetric polynomials in the D_i),
iterated blow-ups of non-transversal strata and the description of the poset of the new
stratification (first question) are not formalized; the geometric inputs are hypotheses.
-/

open OMA.S_mo_419175

theorem OMA.solution : type_of% @OMA.S_mo_419175.main := by
  intro A R _ _ _ ι s d E φ hne h1 hmid hprod
  classical
  have key : ∀ t ∈ s.powerset,
      φ ((∏ i ∈ t, algebraMap A R (d i)) * ∏ i ∈ s \ t, (-E)) =
        (∏ i ∈ t, d i) * ((-1) ^ (s \ t).card * φ (E ^ (s \ t).card)) := by
    intro t _
    have e : ((-1 : R)) ^ (s \ t).card * E ^ (s \ t).card =
        ((-1 : A) ^ (s \ t).card) • E ^ (s \ t).card := by
      rw [Algebra.smul_def]; simp
    rw [Finset.prod_const, ← map_prod, neg_pow, ← Algebra.smul_def, map_smul, smul_eq_mul,
      e, map_smul, smul_eq_mul]
  have h := congrArg φ hprod
  simp only [sub_eq_add_neg] at h
  rw [Finset.prod_add, map_sum, map_zero, Finset.sum_congr rfl key] at h
  have hsum := Finset.sum_eq_add (s := s.powerset)
    (f := fun t => (∏ i ∈ t, d i) * ((-1) ^ (s \ t).card * φ (E ^ (s \ t).card)))
    s ∅ hne.ne_empty
    (by
      intro t ht hne2
      obtain ⟨hts, ht0⟩ := hne2
      have hsub := Finset.mem_powerset.mp ht
      have hpos : 0 < (s \ t).card := by
        rw [Finset.card_pos, Finset.sdiff_nonempty]
        intro hst
        exact hts (Finset.Subset.antisymm hsub hst)
      have hlt : (s \ t).card < s.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hsub (Finset.nonempty_iff_ne_empty.mpr ht0))
      show (∏ i ∈ t, d i) * ((-1) ^ (s \ t).card * φ (E ^ (s \ t).card)) = 0
      rw [hmid _ hpos hlt]; simp)
    (by intro hh; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl s)) hh)
    (by intro hh; exact absurd (Finset.empty_mem_powerset s) hh)
  rw [hsum] at h
  simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, h1, mul_one, Finset.sdiff_empty,
    Finset.prod_empty, one_mul] at h
  have e2 : ((-1 : A) ^ s.card) * ((-1) ^ s.card) = 1 := by
    rw [← mul_pow]; simp
  calc φ (E ^ s.card) = ((-1 : A) ^ s.card * (-1) ^ s.card) * φ (E ^ s.card) := by
        rw [e2, one_mul]
    _ = (-1) ^ s.card * ((∏ i ∈ s, d i + (-1) ^ s.card * φ (E ^ s.card)) - ∏ i ∈ s, d i) := by
        ring
    _ = (-1) ^ (s.card + 1) * ∏ i ∈ s, d i := by rw [h]; ring
