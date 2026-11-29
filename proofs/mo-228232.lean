import OMAStatements.S_mo_228232
import Mathlib

namespace OMA.P_mo_228232

open Filter OMA.S_mo_228232
open scoped Classical

/-- residues mod i! hit by the elements of X that are at least i -/
noncomputable def hit (i : ℕ) (X : Set ℕ) : Finset ℕ :=
  (Finset.range i.factorial).filter (fun r => ∃ x ∈ X, i ≤ x ∧ x % i.factorial = r)

/-- proportion of the residues mod i! hit by the elements of X that are at least i -/
noncomputable def c (i : ℕ) (X : Set ℕ) : ℝ := ((hit i X).card : ℝ) / (i.factorial : ℝ)

/-- the representing functions: the largest value c i Y over those i at which c i just jumped -/
noncomputable def f (n : ℕ) (Y : Set ℕ) : ℝ :=
  ⨆ i : ℕ, if c i (Y ∩ Set.Icc 1 (n - 1)) < c i Y then c i Y else 0

theorem mem_hit {i : ℕ} {X : Set ℕ} {r : ℕ} :
    r ∈ hit i X ↔ r < i.factorial ∧ ∃ x ∈ X, i ≤ x ∧ x % i.factorial = r := by
  simp [hit]

theorem hit_mono (i : ℕ) {X X' : Set ℕ} (h : X ⊆ X') : hit i X ⊆ hit i X' := by
  intro r hr
  rw [mem_hit] at hr ⊢
  obtain ⟨h1, x, hx, h2, h3⟩ := hr
  exact ⟨h1, x, h hx, h2, h3⟩

theorem fpos (i : ℕ) : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos

theorem c_mono (i : ℕ) {X X' : Set ℕ} (h : X ⊆ X') : c i X ≤ c i X' := by
  unfold c
  apply div_le_div_of_nonneg_right _ (fpos i).le
  exact_mod_cast Finset.card_le_card (hit_mono i h)

theorem c_nonneg (i : ℕ) (X : Set ℕ) : 0 ≤ c i X := by unfold c; positivity

theorem hit_card_le (i : ℕ) (X : Set ℕ) : (hit i X).card ≤ i.factorial := by
  have h : (hit i X).card ≤ (Finset.range i.factorial).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rwa [Finset.card_range] at h

theorem c_le_one (i : ℕ) (X : Set ℕ) : c i X ≤ 1 := by
  unfold c
  rw [div_le_one (fpos i)]
  exact_mod_cast hit_card_le i X

theorem c_succ_le (i : ℕ) (X : Set ℕ) : c (i + 1) X ≤ c i X := by
  have hsub : (hit (i + 1) X).image (fun r => r % i.factorial) ⊆ hit i X := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨r, hr, rfl⟩ := hb
    rw [mem_hit] at hr ⊢
    obtain ⟨h1, x, hx, h2, h3⟩ := hr
    refine ⟨Nat.mod_lt _ i.factorial_pos, x, hx, by omega, ?_⟩
    rw [← h3]
    exact (Nat.mod_mod_of_dvd x (Nat.factorial_dvd_factorial (Nat.le_succ i))).symm
  have hcard : (hit (i + 1) X).card ≤
      (i + 1) * ((hit (i + 1) X).image (fun r => r % i.factorial)).card := by
    apply Finset.card_le_mul_card_image
    intro b _
    have hle : ((hit (i + 1) X).filter (fun r => r % i.factorial = b)).card ≤
        (Finset.range (i + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun r => r / i.factorial)
      · intro r hr
        have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
        have h1 := (mem_hit.mp hr'.1).1
        rw [Nat.factorial_succ] at h1
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Nat.div_lt_iff_lt_mul i.factorial_pos).mpr h1))
      · intro r hr s hs h
        have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
        have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
        have h' : r / i.factorial = s / i.factorial := h
        rw [← Nat.div_add_mod r i.factorial, ← Nat.div_add_mod s i.factorial, h', hr'.2, hs'.2]
    rwa [Finset.card_range] at hle
  have h2 : ((hit (i + 1) X).card : ℝ) ≤ ((i : ℝ) + 1) * ((hit i X).card : ℝ) := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  unfold c
  rw [div_le_div_iff₀ (fpos _) (fpos _)]
  push_cast [Nat.factorial_succ]
  nlinarith [mul_le_mul_of_nonneg_right h2 (fpos i).le]

theorem c_anti (X : Set ℕ) : Antitone (fun i => c i X) :=
  antitone_nat_of_succ_le (fun i => c_succ_le i X)

theorem hit_eventually (i : ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) :
    ∀ᶠ n in atTop, hit i (X ∩ Set.Icc 1 n) = hit i X := by
  have h1 : ∀ r ∈ Finset.range i.factorial,
      ∀ᶠ n in atTop, r ∈ hit i X → r ∈ hit i (X ∩ Set.Icc 1 n) := by
    intro r _
    by_cases hr : r ∈ hit i X
    · obtain ⟨h1, x, hx, h2, h3⟩ := mem_hit.mp hr
      filter_upwards [eventually_ge_atTop x] with n hn _
      exact mem_hit.mpr ⟨h1, x, ⟨hx, hX x hx, hn⟩, h2, h3⟩
    · exact Eventually.of_forall (fun n h => absurd h hr)
  have h2 := (Filter.eventually_all_finset _).mpr h1
  filter_upwards [h2] with n hn
  apply Finset.Subset.antisymm (hit_mono i Set.inter_subset_left)
  intro r hr
  exact hn r (Finset.mem_range.mpr (mem_hit.mp hr).1) hr

theorem c_eventually (i : ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) :
    ∀ᶠ n in atTop, c i (X ∩ Set.Icc 1 n) = c i X := by
  filter_upwards [hit_eventually i X hX] with n hn
  unfold c
  rw [hn]

theorem c_zero_of (i n : ℕ) (X : Set ℕ) (h : n < i ∨ n = 0) : c i (X ∩ Set.Icc 1 n) = 0 := by
  have : hit i (X ∩ Set.Icc 1 n) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨r, hr⟩
    obtain ⟨_, x, ⟨_, hx1, hx2⟩, h2, _⟩ := mem_hit.mp hr
    omega
  unfold c
  rw [this]
  simp

theorem f_eq (X : Set ℕ) (n : ℕ) : f n (X ∩ Set.Icc 1 n) =
    ⨆ i : ℕ, if c i (X ∩ Set.Icc 1 (n - 1)) < c i (X ∩ Set.Icc 1 n)
      then c i (X ∩ Set.Icc 1 n) else 0 := by
  have : X ∩ Set.Icc 1 n ∩ Set.Icc 1 (n - 1) = X ∩ Set.Icc 1 (n - 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx, _, _⟩, h1, h2⟩
      exact ⟨hx, h1, h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨hx, h1, by omega⟩, h1, h2⟩
  unfold f
  rw [this]

theorem term_bdd (X : Set ℕ) (n : ℕ) : BddAbove (Set.range (fun i : ℕ =>
    if c i (X ∩ Set.Icc 1 (n - 1)) < c i (X ∩ Set.Icc 1 n)
      then c i (X ∩ Set.Icc 1 n) else 0)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  split_ifs
  · exact c_le_one _ _
  · exact zero_le_one

theorem term_nonneg (X : Set ℕ) (n i : ℕ) : (0 : ℝ) ≤
    if c i (X ∩ Set.Icc 1 (n - 1)) < c i (X ∩ Set.Icc 1 n)
      then c i (X ∩ Set.Icc 1 n) else 0 := by
  split_ifs
  · exact c_nonneg _ _
  · exact le_refl _

theorem f_le (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) (i : ℕ) :
    ∀ᶠ n in atTop, f n (X ∩ Set.Icc 1 n) ≤ c i X := by
  have ev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range i, c j (X ∩ Set.Icc 1 n) = c j X :=
    (Filter.eventually_all_finset _).mpr (fun j _ => c_eventually j X hX)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rw [f_eq]
  apply ciSup_le
  intro j
  split_ifs with h
  · by_cases hj : j < i
    · have e1 := hN n (by omega) j (Finset.mem_range.mpr hj)
      have e2 := hN (n - 1) (by omega) j (Finset.mem_range.mpr hj)
      rw [e1, e2] at h
      exact absurd h (lt_irrefl _)
    · exact (c_mono j Set.inter_subset_left).trans (c_anti X (not_lt.mp hj))
  · exact c_nonneg _ _

theorem c_bdd (X : Set ℕ) : BddBelow (Set.range (fun i => c i X)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact c_nonneg i X

theorem f_ge (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) (N : ℕ) :
    ∃ n, N ≤ n ∧ (⨅ i, c i X) ≤ f n (X ∩ Set.Icc 1 n) := by
  have hL : (⨅ i, c i X) ≤ c N X := ciInf_le (c_bdd X) N
  by_cases h0 : c N X = 0
  · refine ⟨N, le_refl _, ?_⟩
    rw [f_eq]
    rw [h0] at hL
    exact hL.trans (le_ciSup_of_le (term_bdd X N) 0 (term_nonneg X N 0))
  · have hex : ∃ n, c N (X ∩ Set.Icc 1 n) = c N X := (c_eventually N X hX).exists
    have hspec := Nat.find_spec hex
    have hmin := fun k => Nat.find_min hex (m := k)
    generalize Nat.find hex = n at hspec hmin
    have hn : N ≤ n ∧ n ≠ 0 := by
      by_contra hcon
      have : n < N ∨ n = 0 := by omega
      rw [c_zero_of N n X this] at hspec
      exact h0 hspec.symm
    refine ⟨n, hn.1, ?_⟩
    rw [f_eq]
    apply hL.trans
    apply le_ciSup_of_le (term_bdd X n) N
    have hlt : c N (X ∩ Set.Icc 1 (n - 1)) < c N (X ∩ Set.Icc 1 n) := by
      rw [hspec]
      exact lt_of_le_of_ne (c_mono N Set.inter_subset_left) (hmin (n - 1) (by omega))
    rw [if_pos hlt, hspec]

theorem limsup_eq (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) :
    limsup (fun n : ℕ => ((f n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop =
      (((⨅ i, c i X : ℝ)) : EReal) := by
  apply le_antisymm
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
    have hz1' : (⨅ i, c i X) < z := by exact_mod_cast hz1
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hz1'
    have h1 : limsup (fun n : ℕ => ((f n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop ≤
        ((c i X : ℝ) : EReal) := by
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [f_le X hX i] with n hn
      exact_mod_cast hn
    have h2 : ((c i X : ℝ) : EReal) < (z : EReal) := by exact_mod_cast hi
    exact lt_irrefl _ (hz2.trans_le (h1.trans h2.le))
  · apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, h⟩ := f_ge X hX N
    exact ⟨n, hn, by exact_mod_cast h⟩

/-! ### Upper density of unions of progressions -/

theorem cnt_eq (A : Set ℕ) (n : ℕ) : (A ∩ Set.Icc 1 n).ncard =
    ((Finset.Icc 1 n).filter (fun y => y ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
  tauto

theorem ratio_nonneg (A : Set ℕ) (n : ℕ) : (0 : ℝ) ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n := by
  positivity

theorem ratio_le_one (A : Set ℕ) (n : ℕ) : ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ 1 := by
  have h : (A ∩ Set.Icc 1 n).ncard ≤ n := by
    rw [cnt_eq]
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simp
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast h

theorem ud_le (A : Set ℕ) (b : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ b) : upperDensity A ≤ b :=
  Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (ratio_nonneg A)) h

theorem le_ud (A : Set ℕ) (b : ℝ)
    (h : ∃ᶠ n : ℕ in atTop, b ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n) : b ≤ upperDensity A :=
  Filter.le_limsup_of_frequently_le h
    (Filter.isBoundedUnder_of ⟨1, fun n => ratio_le_one A n⟩)

theorem ud_nonneg (A : Set ℕ) : 0 ≤ upperDensity A :=
  le_ud A 0 (Eventually.of_forall (ratio_nonneg A)).frequently

theorem ap_count (a d n : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun y => y ∈ AP a d)).card ≤ n / d + 1 := by
  rw [← Finset.card_range (n / d + 1)]
  apply Finset.card_le_card_of_injOn (fun y => (y - a) / d)
  · intro y hy
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have h1 := (Finset.mem_Icc.mp hy'.1).2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  · intro y hy z hz h
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    obtain ⟨k, rfl⟩ := hy'.2
    obtain ⟨l, rfl⟩ := hz'.2
    have h' : (a + k * d - a) / d = (a + l * d - a) / d := h
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hd,
      Nat.mul_div_cancel _ hd] at h'
    rw [h']

theorem ud_union_le (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    upperDensity (⋃ p ∈ I, AP p.1 p.2) ≤ ∑ p ∈ I, (1 : ℝ) / p.2 := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  apply ud_le
  obtain ⟨N, hN⟩ := exists_nat_gt ((I.card : ℝ) / δ)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rw [cnt_eq]
  have h1 : ((Finset.Icc 1 n).filter (fun y => y ∈ ⋃ p ∈ I, AP p.1 p.2)).card ≤
      ∑ p ∈ I, (n / p.2 + 1) := by
    calc ((Finset.Icc 1 n).filter (fun y => y ∈ ⋃ p ∈ I, AP p.1 p.2)).card
        ≤ (I.biUnion fun p => (Finset.Icc 1 n).filter (fun y => y ∈ AP p.1 p.2)).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter, Set.mem_iUnion, Finset.mem_biUnion, exists_prop] at hy ⊢
          obtain ⟨h1, p, hp, h2⟩ := hy
          exact ⟨p, hp, h1, h2⟩
      _ ≤ ∑ p ∈ I, ((Finset.Icc 1 n).filter (fun y => y ∈ AP p.1 p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ I, (n / p.2 + 1) :=
          Finset.sum_le_sum (fun p hp => ap_count _ _ _ (hI p hp).2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : ((∑ p ∈ I, (n / p.2 + 1) : ℕ) : ℝ) ≤ n * ∑ p ∈ I, (1 : ℝ) / p.2 + I.card := by
    push_cast
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ p ∈ I, (((n / p.2 : ℕ) : ℝ)) ≤ ∑ p ∈ I, (n : ℝ) * (1 / (p.2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      rw [mul_one_div]
      exact Nat.cast_div_le
    linarith
  have h3 : (I.card : ℝ) < δ * n := by
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    nlinarith
  have h4 : (((Finset.Icc 1 n).filter (fun y => y ∈ ⋃ p ∈ I, AP p.1 p.2)).card : ℝ) ≤
      ((∑ p ∈ I, (n / p.2 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ hn0]
  have h5 : (∑ p ∈ I, (1 : ℝ) / p.2 + δ) * n = n * ∑ p ∈ I, (1 : ℝ) / p.2 + δ * n := by ring
  linarith

theorem set_bdd (X : Set ℕ) :
    BddBelow {δ : ℝ | ∃ A : Set ℕ, IsAPUnion A ∧ X ⊆ A ∧ δ = upperDensity A} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, _, _, rfl⟩
  exact ud_nonneg A

theorem buck_le (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) (i : ℕ) : upperBuck X ≤ c i X := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm0 : 0 < i.factorial := i.factorial_pos
  have him : i ≤ i.factorial := Nat.self_le_factorial i
  have hcdef : c i X = ((hit i X).card : ℝ) / (i.factorial : ℝ) := rfl
  have hmem : ∀ x ∈ X, i ≤ x → x % i.factorial ∈ hit i X := fun x hx hix =>
    mem_hit.mpr ⟨Nat.mod_lt _ i.factorial_pos, x, hx, hix, rfl⟩
  generalize i.factorial = m at hm0 him hcdef hmem
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 * m : ℝ) / ε)
  have hDr : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hD0 : 0 < D := by exact_mod_cast hDr
  let I : Finset (ℕ × ℕ) := (Finset.Icc 1 (2 * m)).image (fun x => (x, D)) ∪
    (hit i X).image (fun r => (r + m, m))
  have hI : ∀ p ∈ I, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact ⟨(Finset.mem_Icc.mp hx).1, hD0⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨by show 1 ≤ r + m; omega, hm0⟩
  have hcov : X ⊆ ⋃ p ∈ I, AP p.1 p.2 := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop]
    have hx1 := hX x hx
    by_cases hxs : x ≤ 2 * m
    · refine ⟨(x, D), Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_Icc.mpr ⟨hx1, hxs⟩, rfl⟩), 0, ?_⟩
      simp
    · refine ⟨(x % m + m, m), Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x % m, hmem x hx (by omega), rfl⟩), ?_⟩
      have h1 := Nat.div_add_mod x m
      have h2 : 2 ≤ x / m := (Nat.le_div_iff_mul_le hm0).mpr (by omega)
      obtain ⟨q, hq⟩ : ∃ q, x / m = q + 1 := ⟨x / m - 1, by omega⟩
      rw [hq] at h1
      have e : m * (q + 1) = q * m + m := by ring
      exact ⟨q, by show x = x % m + m + q * m; omega⟩
  have hsum : ∑ p ∈ I, (1 : ℝ) / p.2 ≤ c i X + ε := by
    have hnn : (0 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 (2 * m)).image (fun x => (x, D)) ∩
        (hit i X).image (fun r => (r + m, m)), (1 : ℝ) / p.2 :=
      Finset.sum_nonneg (fun p _ => by positivity)
    have hui := Finset.sum_union_inter (s₁ := (Finset.Icc 1 (2 * m)).image (fun x => (x, D)))
      (s₂ := (hit i X).image (fun r => (r + m, m))) (f := fun p : ℕ × ℕ => (1 : ℝ) / p.2)
    have hs1 : ∑ p ∈ (Finset.Icc 1 (2 * m)).image (fun x => (x, D)), (1 : ℝ) / p.2 =
        (2 * m : ℝ) * (1 / (D : ℝ)) := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      simp
    have hs2 : ∑ p ∈ (hit i X).image (fun r => (r + m, m)), (1 : ℝ) / p.2 = c i X := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      rw [hcdef]
      simp [div_eq_mul_inv]
    have hsm : (2 * m : ℝ) * (1 / (D : ℝ)) < ε := by
      rw [div_lt_iff₀ hε] at hD
      rw [mul_one_div, div_lt_iff₀ hDr]
      linarith
    show ∑ p ∈ (Finset.Icc 1 (2 * m)).image (fun x => (x, D)) ∪
        (hit i X).image (fun r => (r + m, m)), (1 : ℝ) / p.2 ≤ c i X + ε
    linarith
  exact (csInf_le (set_bdd X) ⟨_, ⟨I, hI, rfl⟩, hcov, rfl⟩).trans
    ((ud_union_le I hI).trans hsum)

theorem ap_mem {a d y x m : ℕ} (hx : x ∈ AP a d) (hdm : d ∣ m) (hay : a ≤ y)
    (hxy : x % m = y % m) : y ∈ AP a d := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : (a + k * d) ≡ y [MOD d] := Nat.ModEq.of_dvd hdm hxy
  have h2 : a ≡ y [MOD d] := by
    have : a + k * d ≡ a [MOD d] := by simp [Nat.ModEq]
    exact this.symm.trans h1
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' hay).mp h2
  exact ⟨l, by rw [mul_comm]; omega⟩

theorem c_le_ud (X A : Set ℕ) (hA : IsAPUnion A) (hXA : X ⊆ A) :
    ∃ i, c i X ≤ upperDensity A := by
  obtain ⟨I, hI, rfl⟩ := hA
  refine ⟨I.sup (fun p => p.1 + p.2), ?_⟩
  have hsup : ∀ p ∈ I, p.1 + p.2 ≤ I.sup (fun p => p.1 + p.2) := fun p hp =>
    Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp
  generalize I.sup (fun p => p.1 + p.2) = i at hsup
  have hm0 : 0 < i.factorial := i.factorial_pos
  have him : i ≤ i.factorial := Nat.self_le_factorial i
  have key : ∀ y, i.factorial ≤ y → y % i.factorial ∈ hit i X → y ∈ ⋃ p ∈ I, AP p.1 p.2 := by
    intro y hy hr
    obtain ⟨_, x, hx, hix, hxm⟩ := mem_hit.mp hr
    have hxA := hXA hx
    simp only [Set.mem_iUnion, exists_prop] at hxA ⊢
    obtain ⟨p, hp, hxp⟩ := hxA
    have hpi := hsup p hp
    have hp1 := hI p hp
    exact ⟨p, hp, ap_mem hxp (Nat.dvd_factorial hp1.2 (by omega)) (by omega) hxm⟩
  have cnt : ∀ k : ℕ, (hit i X).card * k ≤ ((Finset.Icc 1 ((k + 1) * i.factorial)).filter
      (fun y => y ∈ ⋃ p ∈ I, AP p.1 p.2)).card := by
    intro k
    have hprod : (hit i X).card * k = ((hit i X) ×ˢ (Finset.range k)).card := by
      rw [Finset.card_product, Finset.card_range]
    rw [hprod]
    apply Finset.card_le_card_of_injOn (fun q => q.1 + (q.2 + 1) * i.factorial)
    · rintro ⟨r, j⟩ hq
      have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      have hr : r < i.factorial := (mem_hit.mp hq'.1).1
      have hj : j < k := Finset.mem_range.mp hq'.2
      have e1 : i.factorial ≤ (j + 1) * i.factorial := Nat.le_mul_of_pos_left _ (by omega)
      have e2 : (j + 2) * i.factorial ≤ (k + 1) * i.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      have e3 : (j + 2) * i.factorial = (j + 1) * i.factorial + i.factorial := by ring
      have e4 : (r + (j + 1) * i.factorial) % i.factorial = r := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        key _ ?_ ?_⟩)
      · show 1 ≤ r + (j + 1) * i.factorial
        omega
      · show r + (j + 1) * i.factorial ≤ (k + 1) * i.factorial
        omega
      · show i.factorial ≤ r + (j + 1) * i.factorial
        omega
      · show (r + (j + 1) * i.factorial) % i.factorial ∈ hit i X
        rw [e4]
        exact hq'.1
    · rintro ⟨r, j⟩ hq ⟨s, l⟩ hq2 h
      have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      have hq2' := Finset.mem_product.mp (Finset.mem_coe.mp hq2)
      have hr : r < i.factorial := (mem_hit.mp hq'.1).1
      have hs : s < i.factorial := (mem_hit.mp hq2'.1).1
      have h' : r + (j + 1) * i.factorial = s + (l + 1) * i.factorial := h
      have hrs : r = s := by
        have := congrArg (fun t => t % i.factorial) h'
        simp only [Nat.add_mul_mod_self_right] at this
        rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at this
      subst hrs
      have hjl : j + 1 = l + 1 := Nat.eq_of_mul_eq_mul_right hm0 (by omega)
      have hjl' : j = l := by omega
      rw [hjl']
  have hH : ((hit i X).card : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast hit_card_le i X
  have hcm : c i X * (i.factorial : ℝ) = ((hit i X).card : ℝ) := by
    unfold c
    exact div_mul_cancel₀ _ (fpos i).ne'
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  apply le_ud
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨(max K N + 1) * i.factorial, ?_, ?_⟩
  · have : N ≤ max K N := le_max_right _ _
    calc N ≤ (max K N + 1) * 1 := by omega
      _ ≤ (max K N + 1) * i.factorial := Nat.mul_le_mul_left _ hm0
  · rw [cnt_eq]
    have h1 := cnt (max K N)
    have hk : (K : ℝ) ≤ ((max K N : ℕ) : ℝ) := by exact_mod_cast le_max_left K N
    generalize max K N = k at h1 hk
    have h1' : ((hit i X).card : ℝ) * k ≤ (((Finset.Icc 1 ((k + 1) * i.factorial)).filter
      (fun y => y ∈ ⋃ p ∈ I, AP p.1 p.2)).card : ℝ) := by exact_mod_cast h1
    have hεk : 1 ≤ ε * ((k : ℝ) + 1) := by
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    have hF := fpos i
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have e : (c i X - ε) * (((k : ℝ) + 1) * (i.factorial : ℝ)) =
        ((hit i X).card : ℝ) * ((k : ℝ) + 1) - ε * ((k : ℝ) + 1) * (i.factorial : ℝ) := by
      rw [← hcm]
      ring
    have e2 : (i.factorial : ℝ) ≤ ε * ((k : ℝ) + 1) * (i.factorial : ℝ) := by nlinarith
    rw [e]
    linarith

theorem buck_eq (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) : upperBuck X = ⨅ i, c i X := by
  apply le_antisymm
  · exact le_ciInf (fun i => buck_le X hX i)
  · apply le_csInf
    · refine ⟨_, _, ⟨{(1, 1)}, by simp, rfl⟩, ?_, rfl⟩
      intro x hx
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact ⟨x - 1, by have := hX x hx; omega⟩
    · rintro _ ⟨A, hA, hXA, rfl⟩
      obtain ⟨i, hi⟩ := c_le_ud X A hA hXA
      exact (ciInf_le (c_bdd X) i).trans hi

end OMA.P_mo_228232

theorem OMA.solution : type_of% @OMA.S_mo_228232.main :=
  ⟨OMA.P_mo_228232.f, fun X hX => by
    rw [OMA.P_mo_228232.buck_eq X hX, OMA.P_mo_228232.limsup_eq X hX]⟩
