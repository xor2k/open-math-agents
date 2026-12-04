import OMAStatements.S_oeis_a281012
import Mathlib

open OMA.S_oeis_a281012

namespace A281012Proof

def triangle (k : ℕ) : ℕ := k * (k + 1) / 2

lemma twice_triangle (k : ℕ) : 2 * triangle k = k * (k + 1) := by
  have hm : k * (k + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [Nat.mul_mod, h]
      simp
    · have h' : (k + 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, h']
      simp
  have hh := Nat.div_add_mod (k * (k + 1)) 2
  rw [hm, Nat.add_zero] at hh
  exact hh

lemma le_triangle {k : ℕ} (hk : 0 < k) : k ≤ triangle k := by
  have h := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
  rw [← twice_triangle] at h
  omega

def step (n k : ℕ) : Prop :=
  ∃ l : ℕ, k < l ∧ 2 * n = k * l ∧ (k + l) % 2 = 1

lemma step_iff {n k : ℕ} :
    step n k ↔ triangle k ≤ n ∧ k ∣ n - triangle k := by
  have ht := twice_triangle k
  constructor
  · rintro ⟨l, hkl, hn, hp⟩
    have hl : l = k + 1 + 2 * ((l - k) / 2) := by omega
    let q := (l - k) / 2
    have he : n = triangle k + k * q := by
      change l = k + 1 + 2 * q at hl
      rw [hl, Nat.mul_add, ← ht] at hn
      nlinarith only [hn]
    refine ⟨by omega, q, ?_⟩
    omega
  · rintro ⟨htn, q, hq⟩
    refine ⟨k + 1 + 2 * q, by omega, ?_, by omega⟩
    have he : n = triangle k + k * q := by omega
    rw [he, Nat.mul_add, ht]
    ring

instance (n k : ℕ) : Decidable (step n k) :=
  decidable_of_iff _ step_iff.symm

lemma div_step {x k : ℕ} (hk : 0 < k) :
    (((x + 1) / k : ℕ) : ℤ) - (x / k : ℕ) =
      if k ∣ x + 1 then 1 else 0 := by
  have hx : x + 1 = x % k + 1 + k * (x / k) := by
    have h := Nat.div_add_mod x k
    omega
  have hr := Nat.mod_lt x hk
  have hdiv : (x + 1) / k = (x % k + 1) / k + x / k := by
    conv_lhs => rw [hx]
    exact Nat.add_mul_div_left _ _ hk
  have hdvd : k ∣ x + 1 ↔ k ∣ x % k + 1 := by
    conv_lhs => rw [hx, Nat.add_comm]
    exact (Nat.dvd_add_iff_right (dvd_mul_right k (x / k))).symm
  simp only [hdiv, hdvd]
  by_cases h : x % k + 1 = k
  · rw [h, Nat.div_self hk, if_pos (dvd_refl k)]
    push_cast
    omega
  · have hl : x % k + 1 < k := by omega
    have hh : ¬ k ∣ x % k + 1 := by
      intro hd
      have := Nat.le_of_dvd (show 0 < x % k + 1 by omega) hd
      omega
    rw [Nat.div_eq_of_lt hl, Nat.zero_add, if_neg hh, sub_self]

lemma column_step {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (columnValue n k : ℤ) - (columnValue (n - 1) k : ℤ) =
      if step n k then 1 else 0 := by
  classical
  simp only [step_iff]
  change ((if triangle k ≤ n then (n - triangle k) / k + 1 else 0 : ℕ) : ℤ) -
      ((if triangle k ≤ n - 1 then (n - 1 - triangle k) / k + 1 else 0 : ℕ) : ℤ) = _
  rcases lt_trichotomy (triangle k) n with h | h | h
  · have ht : triangle k ≤ n - 1 := by omega
    have he : n - triangle k = (n - 1 - triangle k) + 1 := by omega
    simp only [if_pos h.le, if_pos ht, Nat.cast_add, add_sub_add_right_eq_sub,
      and_iff_right h.le, he]
    exact div_step hk
  · simp [h, hn]
  · have ht : ¬ triangle k ≤ n - 1 := by omega
    simp [h.not_ge, ht]

def upper (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d ^ 2 < 2 * n)

def lower (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => 2 * d ^ 2 < n)

def posSteps (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => step n k ∧ k % 2 = 1)

def negSteps (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => step n k ∧ ¬ k % 2 = 1)

lemma mem_upper {n d : ℕ} (hn : 0 < n) :
    d ∈ upper n ↔ d ∣ n ∧ d ^ 2 < 2 * n := by
  simp [upper, Nat.mem_divisors, hn.ne']

lemma mem_lower {n d : ℕ} (hn : 0 < n) :
    d ∈ lower n ↔ d ∣ n ∧ 2 * d ^ 2 < n := by
  simp [lower, Nat.mem_divisors, hn.ne']

lemma posSteps_eq {n : ℕ} (hn : 0 < n) :
    posSteps n = (upper n).filter (fun d => d % 2 = 1) := by
  ext k
  simp only [posSteps, Finset.mem_filter, Finset.mem_Icc, mem_upper hn]
  constructor
  · rintro ⟨⟨hk, _⟩, ⟨l, hkl, he, hp⟩, ho⟩
    have hl : l = 2 * (l / 2) := by omega
    refine ⟨⟨⟨l / 2, ?_⟩, ?_⟩, ho⟩
    · rw [hl] at he
      nlinarith only [he]
    · rw [he, pow_two]
      exact Nat.mul_lt_mul_of_pos_left hkl (by omega)
  · rintro ⟨⟨hd, hs⟩, ho⟩
    have hk : 0 < k := by omega
    have hkn := Nat.le_of_dvd hn hd
    obtain ⟨q, hq⟩ := hd
    have he : 2 * n = k * (2 * q) := by rw [hq]; ring
    have hkl : k < 2 * q := by
      rw [he, pow_two] at hs
      exact Nat.lt_of_mul_lt_mul_left hs
    exact ⟨⟨by omega, hkn⟩, ⟨2 * q, hkl, he, by omega⟩, ho⟩

lemma double_dvd_iff {n d q : ℕ} (hd : 0 < d) (hq : n = d * q) :
    2 * d ∣ n ↔ q % 2 = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    have he : d * q = d * (2 * r) := by rw [← hq, hr]; ring
    have eq := Nat.mul_left_cancel hd he
    omega
  · intro hm
    refine ⟨q / 2, ?_⟩
    have eq : q = 2 * (q / 2) := by omega
    calc
      n = d * q := hq
      _ = (2 * d) * (q / 2) := by
        conv_lhs => rw [eq]
        ring

lemma pos_of_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : 0 < d := by
  by_contra! h
  have he : d = 0 := by omega
  simp [he, hn.ne'] at hd

lemma negSteps_double {n d : ℕ} (hn : 0 < n) :
    2 * d ∈ negSteps n ↔ d ∈ (lower n).filter (fun b => ¬ 2 * b ∣ n) := by
  simp only [negSteps, Finset.mem_filter, Finset.mem_Icc, mem_lower hn]
  constructor
  · rintro ⟨⟨hd, _⟩, ⟨q, hlt, he, hp⟩, _⟩
    have hq : n = d * q := by nlinarith only [he]
    have hh := Nat.mul_lt_mul_of_pos_left hlt (show 0 < d by omega)
    refine ⟨⟨⟨q, hq⟩, ?_⟩, ?_⟩
    · nlinarith only [hh, hq]
    · rw [double_dvd_iff (show 0 < d by omega) hq]
      omega
  · rintro ⟨⟨hdiv, hs⟩, hb⟩
    have hd := pos_of_dvd hn hdiv
    obtain ⟨q, hq⟩ := hdiv
    have he : 2 * n = (2 * d) * q := by rw [hq]; ring
    have hlt : 2 * d < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [pow_two, hq] at hs
      nlinarith only [hs]
    have hm : q % 2 ≠ 0 := by
      simpa only [double_dvd_iff hd hq] using hb
    have hkn : 2 * d ≤ n := by
      have hh := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
      rw [hq]
      nlinarith only [hh]
    exact ⟨⟨by omega, hkn⟩, ⟨q, hlt, he, by omega⟩, by omega⟩

lemma upper_double {n d : ℕ} (hn : 0 < n) :
    2 * d ∈ (upper n).filter (fun b => ¬ b % 2 = 1) ↔
      d ∈ (lower n).filter (fun b => 2 * b ∣ n) := by
  simp only [Finset.mem_filter, mem_upper hn, mem_lower hn]
  constructor
  · rintro ⟨⟨hd, hs⟩, _⟩
    have he : d ∣ n := dvd_trans ⟨2, by ring⟩ hd
    exact ⟨⟨he, by nlinarith only [hs]⟩, hd⟩
  · rintro ⟨⟨_, hs⟩, hd⟩
    exact ⟨⟨hd, by nlinarith only [hs]⟩, by omega⟩

lemma card_double {s t : Finset ℕ} (h : ∀ d, 2 * d ∈ t ↔ d ∈ s)
    (ht : ∀ b ∈ t, b % 2 = 0) : s.card = t.card := by
  refine Finset.card_bij (fun d _ => 2 * d) (fun d hd => (h d).2 hd) ?_ ?_
  · intro a _ b _ he
    omega
  · intro b hb
    have he : 2 * (b / 2) = b := by have := ht b hb; omega
    refine ⟨b / 2, (h _).1 ?_, he⟩
    rwa [he]

def sign (k : ℕ) : ℤ := if k % 2 = 1 then 1 else -1

lemma diagonal_diff {n : ℕ} (hn : 0 < n) :
    diagonal n - diagonal (n - 1) = (posSteps n).card - (negSteps n).card := by
  have hext :
      (∑ k ∈ Finset.Icc 1 (n - 1), sign k * (columnValue (n - 1) k : ℤ)) =
        ∑ k ∈ Finset.Icc 1 n, sign k * (columnValue (n - 1) k : ℤ) := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk hm
      rw [Finset.mem_Icc] at hk hm
      have ht := le_triangle (k := k) (by omega)
      have hz : ¬ triangle k ≤ n - 1 := by omega
      change sign k * ((if triangle k ≤ n - 1 then
        (n - 1 - triangle k) / k + 1 else 0 : ℕ) : ℤ) = 0
      simp [hz]
  calc
    diagonal n - diagonal (n - 1) =
        ∑ k ∈ Finset.Icc 1 n, sign k * (if step n k then 1 else 0) := by
      change (∑ k ∈ Finset.Icc 1 n, sign k * (columnValue n k : ℤ)) -
        (∑ k ∈ Finset.Icc 1 (n - 1), sign k * (columnValue (n - 1) k : ℤ)) = _
      rw [hext, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← mul_sub, column_step hn (by omega)]
    _ = ∑ k ∈ Finset.Icc 1 n,
          ((if step n k ∧ k % 2 = 1 then (1 : ℤ) else 0) -
           (if step n k ∧ ¬ k % 2 = 1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hs : step n k <;> by_cases hp : k % 2 = 1 <;> simp [sign, hs, hp]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_boole, posSteps, negSteps]

lemma middle_partition (n : ℕ) :
    middleDivisorCount n + (lower n).card = (upper n).card := by
  have hm : (upper n).filter (fun d => n ≤ 2 * d ^ 2) =
      n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
    ext d
    simp only [upper, Finset.mem_filter]
    tauto
  have hl : (upper n).filter (fun d => ¬ n ≤ 2 * d ^ 2) = lower n := by
    ext d
    simp only [upper, lower, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨hd, _⟩, hl⟩
      exact ⟨hd, hl⟩
    · rintro ⟨hd, hl⟩
      exact ⟨⟨hd, by omega⟩, hl⟩
  unfold middleDivisorCount
  rw [← hm, ← hl]
  exact Finset.card_filter_add_card_filter_not _

lemma diff_eq_middle {n : ℕ} (hn : 0 < n) :
    diagonal n - diagonal (n - 1) = (middleDivisorCount n : ℤ) := by
  have hu := Finset.card_filter_add_card_filter_not (s := upper n) (fun d => d % 2 = 1)
  have hl := Finset.card_filter_add_card_filter_not (s := lower n) (fun d => 2 * d ∣ n)
  have he := card_double (fun d => upper_double (d := d) hn)
    (fun b hb => by
      have h := (Finset.mem_filter.mp hb).2
      omega)
  have hs := card_double (fun d => negSteps_double (d := d) hn)
    (fun b hb => by
      have h := (Finset.mem_filter.mp hb).2.2
      omega)
  have hm := middle_partition n
  rw [diagonal_diff hn, posSteps_eq hn, ← hs]
  omega

end A281012Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a281012.main := by
  have h : terraceWidth = middleDivisorCount := by
    funext n
    by_cases hn : 0 < n
    · simp [terraceWidth, A281012Proof.diff_eq_middle hn]
    · have he : n = 0 := by omega
      subst n
      simp [terraceWidth, middleDivisorCount]
  intro j
  rw [h]
