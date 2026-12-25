import OMAStatements.S_mo_419175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419175.main := by
  intro A R _ _ _ ι s d E φ hs h1 hj hprod
  classical
  have key : ∀ t ∈ s.powerset,
      φ ((∏ i ∈ t, algebraMap A R (d i)) * ∏ _i ∈ s \ t, (-E)) =
        (if t = s then ∏ i ∈ s, d i else 0) +
        (if t = ∅ then (-1) ^ s.card * φ (E ^ s.card) else 0) := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have e : (∏ i ∈ t, algebraMap A R (d i)) * ∏ _i ∈ s \ t, (-E) =
        ((∏ i ∈ t, d i) * (-1) ^ (s \ t).card) • E ^ (s \ t).card := by
      rw [Finset.prod_const, neg_pow, Algebra.smul_def, map_mul, map_prod, map_pow, map_neg,
        map_one, mul_assoc]
    rw [e, map_smul, smul_eq_mul]
    by_cases h : t = s
    · subst h
      simp [hs.ne_empty, h1]
    · by_cases h0 : t = ∅
      · subst h0
        simp [h]
      · have hc : (s \ t).card = s.card - t.card := Finset.card_sdiff_of_subset hts
        have hlt : t.card < s.card := Finset.card_lt_card (hts.ssubset_of_ne h)
        have hpos : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        rw [hj _ (by omega) (by omega)]
        simp [h, h0]
  have h2 := congrArg φ hprod
  simp only [sub_eq_add_neg] at h2
  rw [Finset.prod_add, map_sum, map_zero, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at h2
  simp only [Finset.mem_powerset, Finset.Subset.refl, Finset.empty_subset, if_true] at h2
  have h3 : ((-1 : A) ^ s.card) * (-1) ^ s.card = 1 := by
    rw [← mul_pow]; simp
  rw [pow_succ]
  linear_combination ((-1 : A) ^ s.card) * h2 - φ (E ^ s.card) * h3
