import OMAStatements.S_mo_229106

/-!
Proof of correctness and complexity bounds for exact uniform sampling in an integer
cross-polytope (`OMA.S_mo_229106`).

We identify `binom n k = n.choose k`, prove the Delannoy recurrences
`pref d (r + 1) = pref d r + 2 * count d r` and `count (d + 1) r = count d r + pref d r`,
establish the power-of-two rejection-sampling bounds via `Nat.size`, prove binary-search
correctness (`locate_spec`), and show by induction on `d` that `split`/`sample` and
`encodeStep`/`rank` form a bijection on vectors of `L^1`-weight at most `r`.
-/

namespace OMA.MO229106

open Finset
open OMA.S_mo_229106

private lemma binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_div_cancel_left _ (Nat.factorial_pos k)

private lemma count_pos (d r : ℕ) : 0 < count d r := by
  unfold count
  simp only [binom_eq_choose]
  have h0 : 2 ^ 0 * d.choose 0 * r.choose 0 ≤
      ∑ k ∈ range (d + 1), 2 ^ k * d.choose k * r.choose k :=
    Finset.single_le_sum (f := fun k => 2 ^ k * d.choose k * r.choose k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ d))
  simp only [pow_zero, Nat.choose_zero_right, mul_one] at h0
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one h0

private lemma pref_zero (d : ℕ) : pref d 0 = 0 := by
  unfold pref
  refine Finset.sum_eq_zero ?_
  intro k _
  simp [binom_eq_choose, Nat.choose_zero_succ]

private lemma pref_succ (d r : ℕ) : pref d (r + 1) = pref d r + 2 * count d r := by
  unfold pref count
  simp only [binom_eq_choose]
  have h1 : ∀ k : ℕ, 2 ^ (k + 1) * d.choose k * (r + 1).choose (k + 1) =
      2 ^ (k + 1) * d.choose k * r.choose (k + 1) + 2 * (2 ^ k * d.choose k * r.choose k) := by
    intro k
    rw [Nat.choose_succ_succ r k]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, Finset.mul_sum]

private lemma pref_strictMono (d : ℕ) : StrictMono (pref d) := by
  refine strictMono_nat_of_lt_succ ?_
  intro r
  rw [pref_succ]
  have hc := count_pos d r
  omega

private lemma count_succ (d r : ℕ) : count (d + 1) r = count d r + pref d r := by
  unfold count pref
  simp only [binom_eq_choose]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, mul_one]
  have hterm : ∀ k : ℕ, 2 ^ (k + 1) * (d + 1).choose (k + 1) * r.choose (k + 1) =
      2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) +
        2 ^ (k + 1) * d.choose k * r.choose (k + 1) := by
    intro k
    rw [Nat.choose_succ_succ d k]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  have hdrop : ∑ k ∈ range (d + 1), 2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) =
      ∑ k ∈ range d, 2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, mul_zero, zero_mul, add_zero]
  have hcount : 1 + ∑ k ∈ range d, 2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) =
      ∑ k ∈ range (d + 1), 2 ^ k * d.choose k * r.choose k := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one]
    ring
  omega

private lemma count_mono (d : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : count d r₁ ≤ count d r₂ := by
  unfold count
  simp only [binom_eq_choose]
  refine Finset.sum_le_sum ?_
  intro k _
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k h)

private lemma pref_le_two_mul (d r : ℕ) : pref d r ≤ 2 * r * count d r := by
  induction r with
  | zero => simp [pref_zero]
  | succ r ih =>
    rw [pref_succ]
    have hm := count_mono d (Nat.le_succ r)
    nlinarith

private lemma count_le_pow (d r : ℕ) : count d r ≤ (2 * r + 1) ^ d := by
  induction d with
  | zero => simp [count, binom_eq_choose]
  | succ d ih =>
    rw [count_succ, pow_succ']
    have hp := pref_le_two_mul d r
    nlinarith

private lemma size_bounds (c : ℕ) (hc : 0 < c) :
    c ≤ 2 ^ (c - 1).size ∧ 2 ^ (c - 1).size < 2 * c := by
  refine ⟨?_, ?_⟩
  · have hlt := Nat.lt_size_self (c - 1)
    omega
  · by_cases hc1 : c = 1
    · subst hc1; simp
    · have hpos : 0 < (c - 1).size := Nat.size_pos.mpr (by omega)
      have hlt : (c - 1).size - 1 < (c - 1).size := by omega
      have hle : 2 ^ ((c - 1).size - 1) ≤ c - 1 := Nat.lt_size.mp hlt
      have hpow : 2 ^ (c - 1).size = 2 * 2 ^ ((c - 1).size - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega

private lemma locate_spec (f : ℕ → ℕ) (q : ℕ) :
    ∀ fuel lo hi : ℕ, lo < hi → f lo ≤ q → q < f hi → hi - lo ≤ 2 ^ fuel →
      let j := locate f q fuel lo hi
      lo ≤ j ∧ j < hi ∧ f j ≤ q ∧ q < f (j + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hlo hhi hpow
    simp only [pow_zero] at hpow
    have heq : hi = lo + 1 := by omega
    subst heq
    exact ⟨le_rfl, Nat.lt_succ_self lo, hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hlt hlo hhi hpow
    simp only [locate]
    have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
    by_cases hmid : f ((lo + hi) / 2) ≤ q
    · rw [if_pos hmid]
      have h1 : (lo + hi) / 2 < hi := by omega
      have h2 : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by omega
      obtain ⟨a, b, c, d⟩ := ih ((lo + hi) / 2) hi h1 hmid hhi h2
      exact ⟨le_trans (by omega) a, b, c, d⟩
    · rw [if_neg hmid]
      have hqmid : q < f ((lo + hi) / 2) := lt_of_not_ge hmid
      have hne : lo ≠ (lo + hi) / 2 := by
        intro heq
        rw [← heq] at hqmid
        omega
      have h1 : lo < (lo + hi) / 2 := by omega
      have h2 : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by omega
      obtain ⟨a, b, c, d⟩ := ih lo ((lo + hi) / 2) h1 hlo hqmid h2
      exact ⟨a, lt_of_lt_of_le b (by omega), c, d⟩

private lemma split_steps_le (d r q : ℕ) : (split d r q).2.2 ≤ r.size + 3 := by
  unfold split
  dsimp only
  split_ifs <;> dsimp only <;> omega

private lemma split_spec {d r q : ℕ} (hq : q < count (d + 1) r) :
    let s := split d r q
    s.1.natAbs ≤ r ∧ s.2.1 < count d (r - s.1.natAbs) ∧
    s.2.2 ≤ r.size + 3 ∧ encodeStep d r s.1 s.2.1 = q := by
  unfold split
  dsimp only
  by_cases hq0 : q < count d r
  · rw [if_pos hq0]
    dsimp only
    refine ⟨Nat.zero_le r, ?_, by omega, ?_⟩
    · simpa using hq0
    · simp [encodeStep]
  · rw [if_neg hq0]
    have hge : count d r ≤ q := le_of_not_gt hq0
    rw [count_succ] at hq
    let rem := q - count d r
    have hrem_lt : rem < pref d r := by omega
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr : r = 0 := by omega
      subst hr
      rw [pref_zero] at hrem_lt
      omega
    have h0_le : pref d 0 ≤ rem := by rw [pref_zero]; exact Nat.zero_le _
    have hpow : r - 0 ≤ 2 ^ r.size := by
      have := Nat.lt_size_self r
      omega
    obtain ⟨hj0, hjr, hfj, hfjs⟩ :=
      locate_spec (pref d) rem r.size 0 r hr_pos h0_le hrem_lt hpow
    set j := locate (pref d) rem r.size 0 r
    rw [pref_succ] at hfjs
    set a := rem - pref d j
    have ha_lt : a < 2 * count d j := by omega
    by_cases ha : a < count d j
    · rw [if_pos ha]
      dsimp only
      have hnat : ((r - j : ℕ) : ℤ).natAbs = r - j := Int.natAbs_natCast (r - j)
      have hsub : r - ((r - j : ℕ) : ℤ).natAbs = j := by omega
      refine ⟨by omega, ?_, le_rfl, ?_⟩
      · rw [hsub]; exact ha
      · unfold encodeStep
        dsimp only
        have hne : (((r - j : ℕ) : ℤ)) ≠ 0 := by omega
        have hnneg : ¬ ((((r - j : ℕ) : ℤ)) < 0) := by omega
        rw [if_neg hne, if_neg hnneg, hsub]
        omega
    · rw [if_neg ha]
      dsimp only
      have hnat : (-((r - j : ℕ) : ℤ)).natAbs = r - j := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      have hsub : r - (-((r - j : ℕ) : ℤ)).natAbs = j := by omega
      refine ⟨by omega, ?_, le_rfl, ?_⟩
      · rw [hsub]
        omega
      · unfold encodeStep
        dsimp only
        have hneg : (-((r - j : ℕ) : ℤ)) < 0 := by omega
        have hne : (-((r - j : ℕ) : ℤ)) ≠ 0 := ne_of_lt hneg
        rw [if_neg hne, if_pos hneg, hsub]
        omega

private lemma split_encodeStep {d r : ℕ} {x : ℤ} {t : ℕ}
    (hx : x.natAbs ≤ r) (ht : t < count d (r - x.natAbs)) :
    let q := encodeStep d r x t
    q < count (d + 1) r ∧ (split d r q).1 = x ∧ (split d r q).2.1 = t := by
  dsimp only
  by_cases hx0 : x = 0
  · subst hx0
    have hq : encodeStep d r 0 t = t := by simp [encodeStep]
    rw [hq]
    have ht' : t < count d r := by simpa using ht
    have hlt : t < count (d + 1) r := by rw [count_succ]; omega
    refine ⟨hlt, ?_⟩
    simp [split, ht']
  · have hx_pos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
    set j := r - x.natAbs
    have hjr : j < r := by omega
    have hr_pos : 0 < r := by omega
    have hq_def : encodeStep d r x t =
        count d r + pref d j + (if x < 0 then count d j else 0) + t := by
      simp [encodeStep, hx0, j]
    have hrem_lt_succ : (if x < 0 then count d j else 0) + t < 2 * count d j := by
      split_ifs <;> omega
    have hpref_le : pref d (j + 1) ≤ pref d r := (pref_strictMono d).monotone hjr
    have hrem_lt_r : pref d j + (if x < 0 then count d j else 0) + t < pref d r := by
      rw [pref_succ] at hpref_le
      omega
    have hq_lt : encodeStep d r x t < count (d + 1) r := by
      rw [hq_def, count_succ]
      omega
    refine ⟨hq_lt, ?_⟩
    unfold split
    dsimp only
    have hnot_lt : ¬ (encodeStep d r x t < count d r) := by omega
    rw [if_neg hnot_lt]
    have hrem_eq : encodeStep d r x t - count d r =
        pref d j + (if x < 0 then count d j else 0) + t := by omega
    set rem := encodeStep d r x t - count d r
    have h0_le : pref d 0 ≤ rem := by rw [pref_zero]; exact Nat.zero_le _
    have hpow : r - 0 ≤ 2 ^ r.size := by
      have := Nat.lt_size_self r
      omega
    obtain ⟨_, _, hfj', hfjs'⟩ :=
      locate_spec (pref d) rem r.size 0 r hr_pos h0_le (by omega) hpow
    set j' := locate (pref d) rem r.size 0 r
    have hjj' : j' = j := by
      have hlt1 : pref d j' < pref d (j + 1) := by
        rw [pref_succ]
        omega
      have hlt2 : pref d j < pref d (j' + 1) := by omega
      have h1 : j' < j + 1 := (pref_strictMono d).lt_iff_lt.mp hlt1
      have h2 : j < j' + 1 := (pref_strictMono d).lt_iff_lt.mp hlt2
      omega
    rw [hjj']
    have ha_eq : rem - pref d j = (if x < 0 then count d j else 0) + t := by omega
    rw [ha_eq]
    by_cases hxneg : x < 0
    · rw [if_pos hxneg]
      have hnot_a : ¬ (count d j + t < count d j) := by omega
      rw [if_neg hnot_a]
      dsimp only
      have hx_eq : -((r - j : ℕ) : ℤ) = x := by
        have : (r - j : ℕ) = x.natAbs := by omega
        rw [this, Int.ofNat_natAbs_of_nonpos (le_of_lt hxneg)]
        ring
      exact ⟨hx_eq, by omega⟩
    · rw [if_neg hxneg, zero_add, if_pos ht]
      dsimp only
      have hx_eq : ((r - j : ℕ) : ℤ) = x := by
        have : (r - j : ℕ) = x.natAbs := by omega
        rw [this, Int.natAbs_of_nonneg (not_lt.mp hxneg)]
      exact ⟨hx_eq, rfl⟩

private lemma sample_steps_le (d r q : ℕ) : (sample d r q).2 ≤ d * (r.size + 3) := by
  induction d generalizing r q with
  | zero => simp [sample]
  | succ d ih =>
    simp only [sample]
    have hs := split_steps_le d r q
    have hr' : (r - (split d r q).1.natAbs).size ≤ r.size :=
      Nat.size_le_size (Nat.sub_le _ _)
    have hp := ih (r - (split d r q).1.natAbs) (split d r q).2.1
    have hmul : d * ((r - (split d r q).1.natAbs).size + 3) ≤ d * (r.size + 3) :=
      Nat.mul_le_mul_left d (Nat.add_le_add_right hr' 3)
    rw [Nat.succ_mul]
    omega

private lemma sample_correct (d : ℕ) : ∀ r q : ℕ, q < count d r →
    (sample d r q).1.length = d ∧ weight (sample d r q).1 ≤ r ∧ rank r (sample d r q).1 = q := by
  induction d with
  | zero =>
    intro r q hq
    have hc : count 0 r = 1 := by simp [count, binom_eq_choose]
    rw [hc] at hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp [sample, weight, rank]
  | succ d ih =>
    intro r q hq
    simp only [sample, weight, rank]
    obtain ⟨hx, ht, _, henc⟩ := split_spec hq
    obtain ⟨hlen, hw, hrk⟩ := ih (r - (split d r q).1.natAbs) (split d r q).2.1 ht
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      have : (List.map Int.natAbs (sample d (r - (split d r q).1.natAbs) (split d r q).2.1).1).sum ≤
          r - (split d r q).1.natAbs := hw
      omega
    · rw [hlen, hrk, henc]

private lemma rank_sample_inv (d : ℕ) : ∀ (r : ℕ) (xs : List ℤ),
    xs.length = d → weight xs ≤ r →
      rank r xs < count d r ∧ (sample d r (rank r xs)).1 = xs := by
  induction d with
  | zero =>
    intro r xs hlen _
    cases xs with
    | nil =>
      have hc : count 0 r = 1 := by simp [count, binom_eq_choose]
      simp [rank, sample, hc]
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro r xs hlen hw
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [weight, List.map_cons, List.sum_cons] at hw
      have hx : x.natAbs ≤ r := by omega
      have hws : weight xs ≤ r - x.natAbs := by
        unfold weight
        omega
      obtain ⟨hrk, hsamp⟩ := ih (r - x.natAbs) xs hlen hws
      simp only [rank, hlen]
      obtain ⟨hlt, hs1, hs2⟩ := split_encodeStep hx hrk
      refine ⟨hlt, ?_⟩
      simp only [sample, hs1, hs2, hsamp]

end OMA.MO229106

theorem OMA.solution : type_of% @OMA.S_mo_229106.main := by
  intro d r
  refine ⟨OMA.MO229106.count_pos d r, OMA.MO229106.count_le_pow d r,
    OMA.MO229106.size_bounds (OMA.S_mo_229106.count d r) (OMA.MO229106.count_pos d r),
    OMA.MO229106.sample_steps_le d r, OMA.MO229106.sample_correct d r, ?_⟩
  intro xs hlen hw
  obtain ⟨hrk, hsamp⟩ := OMA.MO229106.rank_sample_inv d r xs hlen hw
  refine ⟨OMA.S_mo_229106.rank r xs, ⟨hrk, hsamp⟩, ?_⟩
  intro q ⟨hq, hq_eq⟩
  have hcorr := (OMA.MO229106.sample_correct d r q hq).2.2
  rw [hq_eq] at hcorr
  exact hcorr.symm
