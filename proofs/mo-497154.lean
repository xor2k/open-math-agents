import OMAStatements.S_mo_497154

open Finset Filter
open scoped Topology

namespace OMA.S_mo_497154

-- adapted from `zO` in Erdos1100.erdos_1100.variants.normal_order.R1.H1.lean
private lemma primeFactors_prod_eq_biUnion (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).primeFactors = s.biUnion (fun p => (f p).primeFactors) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hs : ∀ q ∈ s, f q ≠ 0 := fun q hq => hf q (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.primeFactors_mul (hf p (mem_insert_self p s))
      (prod_ne_zero_iff.mpr hs), biUnion_insert, ih hs]

private lemma pp_factors (n : ℕ) :
    (pp n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  unfold pp
  rw [primeFactors_prod_eq_biUnion]
  · ext q
    simp only [mem_biUnion]
    constructor
    · rintro ⟨p, hp, hq⟩
      obtain ⟨hp', hpow⟩ := mem_filter.mp hp
      have hprime := (Nat.mem_primeFactors.mp hp').1
      rw [Nat.primeFactors_prime_pow (k := n.factorization p) (by omega) hprime,
        mem_singleton] at hq
      simpa [hq] using hp
    · intro hq
      obtain ⟨hq', hpow⟩ := mem_filter.mp hq
      refine ⟨q, hq, ?_⟩
      rw [Nat.primeFactors_prime_pow (k := n.factorization q) (by omega)
        (Nat.mem_primeFactors.mp hq').1]
      exact mem_singleton_self q
  · exact fun p hp => pow_ne_zero _ (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.ne_zero

private lemma sqf_factors (n : ℕ) :
    (sqf n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = 1) := by
  exact Nat.primeFactors_prod fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1

private lemma card_factors (n : ℕ) :
    (pp n).primeFactors.card + (sqf n).primeFactors.card = n.primeFactors.card := by
  rw [pp_factors, sqf_factors]
  have heq : n.primeFactors.filter (fun p => n.factorization p = 1) =
      n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p) := by
    ext p
    simp only [mem_filter]
    apply and_congr_right
    intro hp
    have hne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    omega
  rw [heq, card_filter_add_card_filter_not]

private noncomputable def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

private def divisorCount (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card

private noncomputable def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

-- adapted from `Regular299.sum_hit` in Erdos298.erdos_298.variants.natural_density.lean
private lemma sum_hit (x d : ℕ) : ∑ n ∈ Ioc 0 x, hit d n = (x / d : ℕ) := by
  simp [hit, ← Nat.Ioc_filter_dvd_card_eq_div]

-- adapted from `Regular299.cnt_sum` in Erdos298.erdos_298.variants.natural_density.lean
private lemma divisorCount_sum (P : Finset ℕ) (n : ℕ) :
    (divisorCount P n : ℝ) = ∑ p ∈ P, hit p n := by
  simp [divisorCount, hit]

-- adapted from `OMALib.Mertens.real_div_sub_one_le_nat_div` in Erdos298.erdos_298.variants.natural_density.lean
private lemma div_sub_one_le (x p : ℕ) (hp : 0 < p) :
    (x : ℝ) / p - 1 ≤ ((x / p : ℕ) : ℝ) := by
  have h : (x : ℝ) < ((x / p : ℕ) : ℝ) * p + p := by
    exact_mod_cast Nat.lt_div_mul_add (a := x) hp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

-- adapted from `Regular299.first` in Erdos298.erdos_298.variants.natural_density.lean
private lemma first_moment (P : Finset ℕ) (x : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    x * mass P - P.card ≤ ∑ n ∈ Ioc 0 x, (divisorCount P n : ℝ) := by
  simp_rw [divisorCount_sum]
  rw [sum_comm]
  simp_rw [sum_hit]
  calc
    _ = ∑ p ∈ P, ((x : ℝ) / p - 1) := by simp [mass, mul_sum, sum_sub_distrib, div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p hp => div_sub_one_le x p (hP p hp).pos

-- adapted from `Regular299.pair_sum` in Erdos298.erdos_298.variants.natural_density.lean
private lemma pair_sum (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ Ioc 0 x, hit p n * hit q n ≤
      (x : ℝ) * ((1 / (p : ℝ)) * (1 / q)) + (if p = q then (x : ℝ) / p else 0) := by
  by_cases he : p = q
  · subst q
    have hh (n : ℕ) : hit p n * hit p n = hit p n := by
      unfold hit
      split_ifs <;> norm_num
    simp_rw [hh, sum_hit]
    exact (Nat.cast_div_le (α := ℝ)).trans (le_add_of_nonneg_left (by positivity))
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hh (n : ℕ) : hit p n * hit q n = hit (p * q) n := by
      have hd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hit, hd]
      split_ifs <;> simp_all
    simp_rw [hh, sum_hit, if_neg he, add_zero]
    calc
      _ ≤ (x : ℝ) / (p * q : ℕ) := Nat.cast_div_le
      _ = _ := by push_cast; ring

-- adapted from `Regular299.second` in Erdos298.erdos_298.variants.natural_density.lean
private lemma second_moment (P : Finset ℕ) (x : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ n ∈ Ioc 0 x, (divisorCount P n : ℝ)^2 ≤ (x : ℝ) * (mass P)^2 + x * mass P := by
  have hh (n : ℕ) : (divisorCount P n : ℝ)^2 = ∑ p ∈ P, ∑ q ∈ P, hit p n * hit q n := by
    rw [divisorCount_sum, pow_two, sum_mul]
    exact sum_congr rfl fun p _ => mul_sum ..
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [sum_comm (s := Ioc 0 x) (t := P)]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
      ((x : ℝ) * ((1 / (p : ℝ)) * (1 / q)) + (if p = q then (x : ℝ) / p else 0)) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => pair_sum x p q (hP p hp) (hP q hq)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, mass]
      simp only [sum_ite_mem, inter_self]
      simp [mul_sum, sum_mul, pow_two, div_eq_mul_inv]

-- adapted from `Regular299.variance` in Erdos298.erdos_298.variants.natural_density.lean
private lemma variance (P : Finset ℕ) (x : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hc : P.card ≤ x) :
    ∑ n ∈ Ioc 0 x, ((divisorCount P n : ℝ) - mass P)^2 ≤ 3 * x * mass P := by
  have hm : 0 ≤ mass P := by
    unfold mass
    exact sum_nonneg fun _ _ => by positivity
  have hh (n : ℕ) : ((divisorCount P n : ℝ) - mass P)^2 =
      (divisorCount P n : ℝ)^2 - 2 * mass P * (divisorCount P n : ℝ) + (mass P)^2 := by ring
  simp_rw [hh]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have hcr : (P.card : ℝ) ≤ x := Nat.cast_le.mpr hc
  nlinarith only [first_moment P x hP, second_moment P x hP,
    mul_nonneg hm (sub_nonneg.mpr (first_moment P x hP)), mul_nonneg hm (sub_nonneg.mpr hcr)]

private lemma exists_mass_gt (b : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ b < mass P := by
  let f : ℕ → ℝ := Set.indicator {p | Nat.Prime p} (fun p => (1 : ℝ) / p)
  have hf (p : ℕ) : 0 ≤ f p :=
    Set.indicator_nonneg (fun _ _ => by positivity) p
  have htop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp
    not_summable_one_div_on_primes
  obtain ⟨m, hm⟩ := (htop.eventually_gt_atTop b).exists
  refine ⟨(range m).filter Nat.Prime, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have he : mass ((range m).filter Nat.Prime) = ∑ p ∈ range m, f p := by
    exact (sum_indicator_eq_sum_filter (range m) (fun (_ : ℕ) (p : ℕ) => (1 : ℝ) / p)
      (fun _ => {p : ℕ | p.Prime}) id).symm
  rwa [he]

private lemma divisorCount_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : n ≠ 0) : divisorCount P n ≤ n.primeFactors.card := by
  apply card_le_card
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hn⟩

/-- The proportion of integers with at most a fixed number of prime factors tends to zero. -/
private lemma few_factors (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      (((Ioc 0 x).filter (fun n => n.primeFactors.card ≤ K)).card : ℝ) ≤ δ * x := by
  obtain ⟨P, hP, hm⟩ := exists_mass_gt (max (2 * (K : ℝ)) (12 / δ))
  have hK : 2 * (K : ℝ) < mass P := (le_max_left _ _).trans_lt hm
  have hδm : 12 < δ * mass P := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hm)
  have hmpos : 0 < mass P := (by positivity : 0 ≤ 2 * (K : ℝ)).trans_lt hK
  have hhalf : 0 < mass P / 2 := div_pos hmpos (by norm_num)
  filter_upwards [eventually_ge_atTop P.card] with x hx
  let E := (Ioc 0 x).filter (fun n => n.primeFactors.card ≤ K)
  have hE : (E.card : ℝ) * (mass P / 2)^2 ≤ 3 * x * mass P := by
    calc
      _ = ∑ _n ∈ E, (mass P / 2)^2 := by simp
      _ ≤ ∑ n ∈ E, ((divisorCount P n : ℝ) - mass P)^2 := by
        apply sum_le_sum
        intro n hn
        have hn' := mem_filter.mp hn
        have hcount : (divisorCount P n : ℝ) ≤ K :=
          Nat.cast_le.mpr ((divisorCount_le P hP (mem_Ioc.mp hn'.1).1.ne').trans hn'.2)
        have hle : mass P / 2 ≤ mass P - (divisorCount P n : ℝ) := by linarith
        have hsq := pow_le_pow_left₀ hhalf.le hle 2
        convert hsq using 1
        ring
      _ ≤ ∑ n ∈ Ioc 0 x, ((divisorCount P n : ℝ) - mass P)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
      _ ≤ _ := variance P x hP hx
  have hb : 3 * mass P ≤ δ * (mass P / 2)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hδm.le hmpos.le]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hhalf)
  calc
    (E.card : ℝ) * (mass P / 2)^2 ≤ 3 * x * mass P := hE
    _ = x * (3 * mass P) := by ring
    _ ≤ x * (δ * (mass P / 2)^2) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg x)
    _ = _ := by ring

-- adapted from `Regular299.square_tail` in Erdos298.erdos_298.variants.natural_density.lean
private lemma square_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, ∀ x : ℕ, ∑ a ∈ Icc A x, (1 : ℝ) / (a : ℝ)^2 ≤ δ := by
  have hs : Summable (fun a : ℕ => (1 : ℝ) / (a : ℝ)^2) := by
    simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  let s := ∑' a : ℕ, (1 : ℝ) / (a : ℝ)^2
  obtain ⟨A, hA⟩ :=
    (hs.hasSum.tendsto_sum_nat.eventually_const_lt (show s - δ < s by linarith)).exists
  refine ⟨A, fun x => ?_⟩
  have hd : Disjoint (range A) (Icc A x) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    exact (mem_range.mp ha).not_ge (mem_Icc.mp ha').1
  have h := hs.sum_le_tsum (range A ∪ Icc A x) (fun a _ => by positivity)
  rw [sum_union hd] at h
  change _ ≤ s at h
  linarith

-- adapted from `Regular299.square_mult` in Erdos298.erdos_298.variants.natural_density.lean
private lemma square_mult (x A : ℕ) :
    ((((Icc A x).biUnion fun a => (Ioc 0 x).filter (a^2 ∣ ·)).card) : ℝ) ≤
      x * ∑ a ∈ Icc A x, (1 : ℝ) / (a : ℝ)^2 := by
  calc
    _ ≤ ((∑ a ∈ Icc A x, ((Ioc 0 x).filter (a^2 ∣ ·)).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ = ∑ a ∈ Icc A x, ((x / a^2 : ℕ) : ℝ) := by simp [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ a ∈ Icc A x, (x : ℝ) / (a^2 : ℕ) := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = _ := by simp [mul_sum, div_eq_mul_inv]

/-- A bound on the repeated prime factors holds outside a set of arbitrarily small proportion. -/
private lemma bounded_powerful_factors {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, ∀ x : ℕ,
      (((Ioc 0 x).filter (fun n => A < (pp n).primeFactors.card)).card : ℝ) ≤ δ * x := by
  obtain ⟨A, hA⟩ := square_tail hδ
  refine ⟨A, fun x => ?_⟩
  have hsub : (Ioc 0 x).filter (fun n => A < (pp n).primeFactors.card) ⊆
      (Icc A x).biUnion (fun a => (Ioc 0 x).filter (a^2 ∣ ·)) := by
    intro n hn
    obtain ⟨hnx, hcard⟩ := mem_filter.mp hn
    have hn0 := (mem_Ioc.mp hnx).1
    have hex : ∃ p ∈ (pp n).primeFactors, A ≤ p := by
      by_contra! h
      have hsub : (pp n).primeFactors ⊆ range A := fun p hp => mem_range.mpr (h p hp)
      have hle := card_le_card hsub
      rw [card_range] at hle
      exact hcard.not_ge hle
    obtain ⟨p, hp, hpA⟩ := hex
    rw [pp_factors] at hp
    obtain ⟨hp, hpow⟩ := mem_filter.mp hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr
      ⟨hpA, (Nat.le_of_dvd hn0 hdiv).trans (mem_Ioc.mp hnx).2⟩,
      mem_filter.mpr ⟨hnx, (hprime.pow_dvd_iff_le_factorization hn0.ne').mpr hpow⟩⟩
  calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := square_mult x A
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hA x) (Nat.cast_nonneg x)

private def good (x : ℕ) : Finset ℕ :=
  (Icc 2 x).filter (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)

private lemma good_subset (x : ℕ) : good x ⊆ Ioc 0 x := by
  intro n hn
  have h := mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨by omega, h.2⟩

/-- A bound on repeated primes and a lower bound on total primes force the comparison. -/
private lemma eventual_count_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) - (1 + 2 * δ * x) ≤ cnt x := by
  obtain ⟨A, hA⟩ := bounded_powerful_factors hδ
  filter_upwards [few_factors (2 * A) hδ] with x hx
  let E := (Ioc 0 x).filter (fun n => A < (pp n).primeFactors.card)
  let F := (Ioc 0 x).filter (fun n => n.primeFactors.card ≤ 2 * A)
  have hsub : Ioc 0 x \ good x ⊆ insert 1 (E ∪ F) := by
    intro n hn
    obtain ⟨hnx, hng⟩ := mem_sdiff.mp hn
    by_cases h1 : n = 1
    · exact mem_insert.mpr (Or.inl h1)
    by_cases he : n ∈ E
    · exact mem_insert_of_mem (mem_union.mpr (Or.inl he))
    by_cases hf : n ∈ F
    · exact mem_insert_of_mem (mem_union.mpr (Or.inr hf))
    exfalso
    apply hng
    have hnx' := mem_Ioc.mp hnx
    have hpp : (pp n).primeFactors.card ≤ A :=
      le_of_not_gt fun h => he (mem_filter.mpr ⟨hnx, h⟩)
    have htotal : 2 * A < n.primeFactors.card :=
      lt_of_not_ge fun h => hf (mem_filter.mpr ⟨hnx, h⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnx'.2⟩, by
      have := card_factors n
      omega⟩
  have hc : ((Ioc 0 x \ good x).card : ℝ) ≤ 1 + 2 * δ * x := by
    calc
      _ ≤ ((insert 1 (E ∪ F)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ((E ∪ F).card : ℝ) + 1 := by exact_mod_cast card_insert_le 1 (E ∪ F)
      _ ≤ (E.card : ℝ) + F.card + 1 := by
        have h : ((E ∪ F).card : ℝ) ≤ (E.card : ℝ) + F.card := by
          exact_mod_cast card_union_le E F
        linarith
      _ ≤ _ := by
        have he : (E.card : ℝ) ≤ δ * x := hA x
        have hf : (F.card : ℝ) ≤ δ * x := hx
        linarith
  have hcard : (Ioc 0 x).card = x := by simp
  rw [card_sdiff_of_subset (good_subset x), Nat.cast_sub (card_le_card (good_subset x)),
    hcard] at hc
  change (x : ℝ) - (1 + 2 * δ * x) ≤ (good x).card
  linarith

private lemma count_le (x : ℕ) : cnt x ≤ x := by
  change (good x).card ≤ x
  simpa using card_le_card (good_subset x)

end OMA.S_mo_497154

open OMA.S_mo_497154 in
theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    let δ : ℝ := (1 - a) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have htop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventual_count_bound hδ, htop.eventually_gt_atTop (1 / (2 * δ))] with x hx hlarge
    have hpos : (0 : ℝ) < x := (by positivity : (0 : ℝ) ≤ 1 / (2 * δ)).trans_lt hlarge
    have hmul : 1 < (x : ℝ) * (2 * δ) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hlarge
    apply (lt_div_iff₀ hpos).2
    have hδeq : a = 1 - 4 * δ := by dsimp [δ]; ring
    rw [hδeq]
    nlinarith only [hx, hmul]
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hpos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
    have hle : (cnt x : ℝ) / x ≤ 1 := (div_le_one hpos).2 (Nat.cast_le.mpr (count_le x))
    exact hle.trans_lt ha
