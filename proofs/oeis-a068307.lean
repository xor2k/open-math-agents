import OMAStatements.S_oeis_a068307

open OMA.S_oeis_a068307
open scoped BigOperators

namespace OMA.P_oeis_a068307

def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n)

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun t => t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1 + t.2 = n)

lemma mem_triples {n p q r : ℕ} :
    (p, q, r) ∈ triples n ↔
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n := by
  simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    obtain ⟨hp, hq, hr, hpq, hqr, hsum⟩ := h
    exact ⟨⟨by omega, by omega, by omega⟩, hp, hq, hr, hpq, hqr, hsum⟩

lemma mem_pairs {n q r : ℕ} :
    (q, r) ∈ pairs n ↔ q.Prime ∧ r.Prime ∧ q ≤ r ∧ q + r = n := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    obtain ⟨hq, hr, hqr, hsum⟩ := h
    exact ⟨⟨by omega, by omega⟩, hq, hr, hqr, hsum⟩

lemma first_eq_two {n p q r : ℕ} (hn : Even n) (h : (p, q, r) ∈ triples n) :
    p = 2 := by
  obtain ⟨hp, hq, hr, hpq, hqr, hsum⟩ := mem_triples.mp h
  by_contra htwo
  have hpmin := hp.two_le
  have op := hp.eq_two_or_odd.resolve_left htwo
  have oq := hq.eq_two_or_odd.resolve_left (by omega)
  have orr := hr.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m, hm⟩ := hn
  omega

lemma card_even (n : ℕ) (hn : Even n) : a n = goldbach2 (n - 2) := by
  change (triples n).card = (pairs (n - 2)).card
  refine Finset.card_bij' (fun t _ => t.2) (fun t _ => (2, t)) ?_ ?_ ?_ ?_
  · rintro ⟨p, q, r⟩ h
    have htwo := first_eq_two hn h
    obtain ⟨_, hq, hr, _, hqr, hsum⟩ := mem_triples.mp h
    exact mem_pairs.mpr ⟨hq, hr, hqr, by omega⟩
  · rintro ⟨q, r⟩ h
    obtain ⟨hq, hr, hqr, hsum⟩ := mem_pairs.mp h
    have hqmin := hq.two_le
    exact mem_triples.mpr ⟨Nat.prime_two, hq, hr, hqmin, hqr, by omega⟩
  · rintro ⟨p, q, r⟩ h
    change (2, q, r) = (p, q, r)
    rw [first_eq_two hn h]
  · intros
    rfl

lemma card_small (n : ℕ) (hn : n < 6) : a n = 0 := by
  change (triples n).card = 0
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, q, r⟩ h
  obtain ⟨hp, hq, hr, _, _, hsum⟩ := mem_triples.mp h
  have := hp.two_le
  have := hq.two_le
  have := hr.two_le
  omega

def fiber (n k : ℕ) : Finset ℕ :=
  (Finset.Icc k ((n - k) / 2)).filter (fun i =>
    k.Prime ∧ i.Prime ∧ (n - i - k).Prime)

lemma card_formula (n : ℕ) : a n =
    ∑ k ∈ Finset.Icc 1 (n / 3), ∑ i ∈ Finset.Icc k ((n - k) / 2),
      if k.Prime ∧ i.Prime ∧ (n - i - k).Prime then 1 else 0 := by
  simp only [Finset.sum_boole]
  change (triples n).card = ∑ k ∈ Finset.Icc 1 (n / 3), (fiber n k).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij'
    (fun t _ => ⟨t.1, t.2.1⟩) (fun t _ => (t.1, t.2, n - t.2 - t.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨k, i, r⟩ h
    obtain ⟨hk, hi, hr, hki, hir, hsum⟩ := mem_triples.mp h
    have hkmin := hk.two_le
    have heq : n - i - k = r := by omega
    simp only [Finset.mem_sigma, fiber, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨hki, by omega⟩, hk, hi, heq ▸ hr⟩
  · rintro ⟨k, i⟩ h
    simp only [Finset.mem_sigma, fiber, Finset.mem_filter, Finset.mem_Icc] at h
    obtain ⟨⟨_, hkb⟩, ⟨hki, hib⟩, hk, hi, hr⟩ := h
    have hkmin := hk.two_le
    change (k, i, n - i - k) ∈ triples n
    exact mem_triples.mpr ⟨hk, hi, hr, hki, by omega, by omega⟩
  · rintro ⟨k, i, r⟩ h
    obtain ⟨_, _, _, _, _, hsum⟩ := mem_triples.mp h
    have heq : n - i - k = r := by omega
    change (k, i, n - i - k) = (k, i, r)
    rw [heq]
  · rintro ⟨k, i⟩ _
    rfl

lemma card_positive (n : ℕ) (hn : Odd n) (hl : 7 ≤ n) (hu : n ≤ 35) : 0 < a n := by
  change 0 < (triples n).card
  apply Finset.card_pos.mpr
  have hpos (p q r : ℕ)
      (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n) :
      (triples n).Nonempty := ⟨(p, q, r), mem_triples.mpr h⟩
  obtain ⟨m, hm⟩ := hn
  interval_cases n <;> first
    | omega
    | exact hpos 2 2 3 (by decide)
    | exact hpos 2 2 5 (by decide)
    | exact hpos 2 2 7 (by decide)
    | exact hpos 3 3 7 (by decide)
    | exact hpos 3 5 7 (by decide)
    | exact hpos 2 2 13 (by decide)
    | exact hpos 3 3 13 (by decide)
    | exact hpos 2 2 17 (by decide)
    | exact hpos 2 2 19 (by decide)
    | exact hpos 3 3 19 (by decide)
    | exact hpos 2 2 23 (by decide)
    | exact hpos 3 3 23 (by decide)
    | exact hpos 3 5 23 (by decide)
    | exact hpos 2 2 29 (by decide)
    | exact hpos 2 2 31 (by decide)

end OMA.P_oeis_a068307

theorem OMA.solution : type_of% @OMA.S_oeis_a068307.main := by
  exact ⟨OMA.P_oeis_a068307.card_even, OMA.P_oeis_a068307.card_small,
    OMA.P_oeis_a068307.card_formula, OMA.P_oeis_a068307.card_positive⟩
