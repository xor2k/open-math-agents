import OMAStatements.S_mo_402676
import Mathlib

/-!
Proof of grid-center approximation bounds for the k-th pairwise Euclidean distance
order statistic, its expectation, and its centered tail probabilities on the unit cube.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.P_mo_402676

open OMA.S_mo_402676

private lemma card_pairIndices (n : ℕ) : (pairIndices n).card = n.choose 2 := by
  let A : Finset (Fin n × Fin n) := pairIndices n
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, pairIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hpB
    exact lt_asymm hpA hpB
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro p hpA hpD
    simp only [A, pairIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
    exact hpA.ne hpD
  have hBD : Disjoint B D := by
    rw [Finset.disjoint_left]
    intro p hpB hpD
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hpB
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
    exact hpB.ne hpD.symm
  have hunion : A ∪ B ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, D, pairIndices,
      Finset.mem_filter, true_and]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [A, pairIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, Prod.fst_swap, Prod.snd_swap, true_and]
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.swap, by simpa [A, pairIndices], by simp⟩
  have hcardD : D.card = n := by
    calc
      D.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro i _
          exact ⟨(i, i), by simp [D], rfl⟩
      _ = n := Fintype.card_fin n
  have htot : A.card + B.card + D.card = n * n := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩),
      Finset.card_union_of_disjoint hAB] at h1
    simpa [Fintype.card_prod, Fintype.card_fin] using h1
  have h2 : 2 * A.card = n * (n - 1) := by
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        change (m + 1) * (m + 1) - (m + 1) = (m + 1) * m
        rw [Nat.mul_succ, Nat.add_sub_cancel]
    omega
  rw [Nat.choose_two_right]
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) (h2.symm.trans (mul_comm 2 A.card))).symm

private lemma kth_le_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) {k : ℕ} (hk : k < s.card)
    (t : ℝ) :
    kth s f k ≤ t ↔ k < (s.filter (fun i => f i ≤ t)).card := by
  classical
  let S : Set ℝ := {u : ℝ | k < (s.filter (fun i => f i ≤ u)).card}
  have hs_ne : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
  have hS_ne : S.Nonempty := by
    refine ⟨s.sup' hs_ne f, ?_⟩
    have hfilt : s.filter (fun i => f i ≤ s.sup' hs_ne f) = s := by
      rw [Finset.filter_eq_self]
      intro i hi
      exact Finset.le_sup' f hi
    change k < (s.filter (fun i => f i ≤ s.sup' hs_ne f)).card
    rw [hfilt]
    exact hk
  have hS_bdd : BddBelow S := by
    refine ⟨s.inf' hs_ne f, fun u hu => ?_⟩
    have hpos : 0 < (s.filter (fun i => f i ≤ u)).card := Nat.zero_lt_of_lt hu
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hi
    exact (Finset.inf'_le f hi.1).trans hi.2
  change sInf S ≤ t ↔ k < (s.filter (fun i => f i ≤ t)).card
  constructor
  · intro hle
    by_contra hnot
    have hcard_le : (s.filter (fun i => f i ≤ t)).card ≤ k := Nat.le_of_not_lt hnot
    let sgt : Finset ι := s.filter (fun i => t < f i)
    have hdisj : Disjoint (s.filter (fun i => f i ≤ t)) sgt := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact not_lt.mpr hi1.2 hi2.2
    have hunion : s.filter (fun i => f i ≤ t) ∪ sgt = s := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, sgt]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases le_or_gt (f i) t with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
    have hsum : (s.filter (fun i => f i ≤ t)).card + sgt.card = s.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hgt_ne : sgt.Nonempty := Finset.card_pos.mp (by omega)
    let t' : ℝ := sgt.inf' hgt_ne f
    have ht_lt : t < t' := by
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hgt_ne f
      change t < sgt.inf' hgt_ne f
      rw [hi₀_eq]
      exact (Finset.mem_filter.mp hi₀).2
    have ht'_lb : ∀ u ∈ S, t' ≤ u := by
      intro u hu
      by_contra hu_lt
      have hu_lt' : u < t' := lt_of_not_ge hu_lt
      have hsub : s.filter (fun i => f i ≤ u) ⊆ s.filter (fun i => f i ≤ t) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        by_contra hnot_le
        have hi_gt : i ∈ sgt := Finset.mem_filter.mpr ⟨hi.1, lt_of_not_ge hnot_le⟩
        have ht'_le : t' ≤ f i := Finset.inf'_le f hi_gt
        linarith [hi.2]
      have hcard_u := Finset.card_le_card hsub
      exact absurd (hu.trans_le hcard_u) (not_lt.mpr hcard_le)
    have ht'_le_inf : t' ≤ sInf S := le_csInf hS_ne ht'_lb
    linarith
  · intro hmem
    exact csInf_le hS_bdd hmem

private lemma kth_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {k : ℕ} (hk : k < s.card)
    {δ : ℝ} (hfg : ∀ i ∈ s, f i ≤ g i + δ) :
    kth s f k ≤ kth s g k + δ := by
  rw [kth_le_iff s f hk]
  have hg : k < (s.filter (fun i => g i ≤ kth s g k)).card :=
    (kth_le_iff s g hk (kth s g k)).mp le_rfl
  refine hg.trans_le (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by linarith [hfg i hi.1, hi.2]⟩

private lemma kth_abs_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {k : ℕ} (hk : k < s.card)
    {δ : ℝ} (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |kth s f k - kth s g k| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := kth_sub_le s f g hk fun i hi => by linarith [(abs_sub_le_iff.mp (hfg i hi)).1]
    linarith
  · have h2 := kth_sub_le s g f hk fun i hi => by linarith [(abs_sub_le_iff.mp (hfg i hi)).2]
    linarith

private lemma dist_point_le {n : ℕ} (x y : Sample n) (i : Fin n) {r : ℝ} (hr : 0 ≤ r)
    (hx0 : |x (i, 0) - y (i, 0)| ≤ r) (hx1 : |x (i, 1) - y (i, 1)| ≤ r) :
    dist (point x i) (point y i) ≤ Real.sqrt 2 * r := by
  rw [Complex.dist_eq, Complex.norm_def]
  have hnonneg : 0 ≤ Real.sqrt 2 * r := mul_nonneg (Real.sqrt_nonneg 2) hr
  rw [Real.sqrt_le_left hnonneg]
  have hsq : Complex.normSq (point x i - point y i) =
      (x (i, 0) - y (i, 0)) ^ 2 + (x (i, 1) - y (i, 1)) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [point, sq]
  rw [hsq]
  have h0 : (x (i, 0) - y (i, 0)) ^ 2 ≤ r ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) hx0
    simpa [sq, abs_mul_abs_self] using h
  have h1 : (x (i, 1) - y (i, 1)) ^ 2 ≤ r ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) hx1
    simpa [sq, abs_mul_abs_self] using h
  have hsqrt : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

private lemma distanceOrder_abs_sub_le {n k : ℕ} (hk : k < n.choose 2) (x y : Sample n)
    {r : ℝ} (hr : 0 ≤ r) (hxy : ∀ c : Coordinates n, |x c - y c| ≤ r) :
    |distanceOrder k x - distanceOrder k y| ≤ 2 * Real.sqrt 2 * r := by
  have hk_card : k < (pairIndices n).card := by rwa [card_pairIndices]
  refine kth_abs_sub_le (pairIndices n) _ _ hk_card fun p _ => ?_
  have hp1 : dist (point x p.1) (point y p.1) ≤ Real.sqrt 2 * r :=
    dist_point_le x y p.1 hr (hxy (p.1, 0)) (hxy (p.1, 1))
  have hp2 : dist (point x p.2) (point y p.2) ≤ Real.sqrt 2 * r :=
    dist_point_le x y p.2 hr (hxy (p.2, 0)) (hxy (p.2, 1))
  rw [abs_sub_le_iff]
  have htr1 := dist_triangle (point x p.1) (point y p.1) (point x p.2)
  have htr2 := dist_triangle (point y p.1) (point y p.2) (point x p.2)
  have htr3 := dist_triangle (point y p.1) (point x p.1) (point y p.2)
  have htr4 := dist_triangle (point x p.1) (point x p.2) (point y p.2)
  rw [dist_comm (point y p.2) (point x p.2)] at htr2
  rw [dist_comm (point y p.1) (point x p.1)] at htr3
  constructor <;> linarith

private lemma continuous_distanceOrder {n k : ℕ} (hk : k < n.choose 2) :
    Continuous (distanceOrder (n := n) k) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (2 * Real.sqrt 2 + 1), by positivity, fun {y} hy => ?_⟩
  have hr : 0 ≤ ε / (2 * Real.sqrt 2 + 1) := by positivity
  have hxy : ∀ c : Coordinates n, |y c - x c| ≤ ε / (2 * Real.sqrt 2 + 1) := fun c => by
    have hc : dist (y c) (x c) ≤ dist y x := dist_le_pi_dist y x c
    rw [Real.dist_eq] at hc
    exact hc.trans hy.le
  have hbound := distanceOrder_abs_sub_le hk y x hr hxy
  rw [Real.dist_eq]
  refine hbound.trans_lt ?_
  have hpos : 0 < 2 * Real.sqrt 2 + 1 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hpos]
  nlinarith [Real.sqrt_nonneg 2]

private lemma gridIndex_approx {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - ((gridIndex q hq x : ℝ) + 1 / 2) / q| ≤ 1 / (2 * q) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : 1 ≤ q := hq
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hqx_nonneg : 0 ≤ (q : ℝ) * x := mul_nonneg hqpos.le hx0
  have hfl_le : (⌊(q : ℝ) * x⌋₊ : ℝ) ≤ (q : ℝ) * x := Nat.floor_le hqx_nonneg
  have hlt_fl : (q : ℝ) * x < (⌊(q : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : ∀ a b : ℝ, a / (q : ℝ) ≤ b / (q : ℝ) ↔ a ≤ b := fun a b =>
    div_le_div_iff_of_pos_right hqpos
  rcases le_or_gt ⌊(q : ℝ) * x⌋₊ (q - 1) with hm | hm
  · have hidx : (gridIndex q hq x : ℝ) = (⌊(q : ℝ) * x⌋₊ : ℝ) := by
      simp [gridIndex, min_eq_right hm]
    rw [hidx, abs_sub_le_iff]
    constructor
    · have h1 : x - ((⌊(q : ℝ) * x⌋₊ : ℝ) + 1 / 2) / q =
          ((q : ℝ) * x - (⌊(q : ℝ) * x⌋₊ : ℝ) - 1 / 2) / q := by
        field_simp [hqpos.ne']
        ring
      have h2 : (1 : ℝ) / (2 * q) = (1 / 2 : ℝ) / q := by
        field_simp [hqpos.ne']
      rw [h1, h2, hdiv]
      linarith
    · have h1 : ((⌊(q : ℝ) * x⌋₊ : ℝ) + 1 / 2) / q - x =
          ((⌊(q : ℝ) * x⌋₊ : ℝ) + 1 / 2 - (q : ℝ) * x) / q := by
        field_simp [hqpos.ne']
      have h2 : (1 : ℝ) / (2 * q) = (1 / 2 : ℝ) / q := by
        field_simp [hqpos.ne']
      rw [h1, h2, hdiv]
      linarith
  · have hm_ge : q ≤ ⌊(q : ℝ) * x⌋₊ := by omega
    have hm_le : ⌊(q : ℝ) * x⌋₊ ≤ q := Nat.floor_le_of_le (by nlinarith)
    have hmin : min (q - 1) ⌊(q : ℝ) * x⌋₊ = q - 1 := min_eq_left (by omega)
    have hidx : (gridIndex q hq x : ℝ) = (q : ℝ) - 1 := by
      simp only [gridIndex, hmin]
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have hx_eq1 : x = 1 := by
      have hq_le_qx : (q : ℝ) ≤ (q : ℝ) * x := by
        have h1 : (q : ℝ) ≤ (⌊(q : ℝ) * x⌋₊ : ℝ) := by exact_mod_cast hm_ge
        exact h1.trans hfl_le
      nlinarith
    rw [hidx, hx_eq1]
    have heq : (1 : ℝ) - (((q : ℝ) - 1) + 1 / 2) / q = 1 / (2 * q) := by
      field_simp [hqpos.ne']
      ring
    rw [heq, abs_of_nonneg (by positivity)]

private noncomputable def unitVol : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma unitVol_univ : unitVol Set.univ = 1 := by
  rw [unitVol, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]

private instance : IsProbabilityMeasure unitVol := ⟨unitVol_univ⟩

private lemma cube_isProb (n : ℕ) : IsProbabilityMeasure (cube n) := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Coordinates n => unitVol))
  infer_instance

private def Q (n : ℕ) : Set (Sample n) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)

private lemma measurableSet_Q (n : ℕ) : MeasurableSet (Q n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma cube_Q (n : ℕ) : cube n (Q n) = 1 := by
  change Measure.pi (fun _ : Coordinates n => unitVol) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  have hunit : unitVol (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitVol, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]
  simp [hunit]

private lemma cube_Q_compl (n : ℕ) : cube n (Q n)ᶜ = 0 := by
  have := cube_isProb n
  rw [prob_compl_eq_zero_iff (measurableSet_Q n)]
  exact cube_Q n

private lemma ae_mem_Q (n : ℕ) : ∀ᵐ x ∂(cube n), x ∈ Q n := by
  rw [ae_iff]
  exact cube_Q_compl n

private noncomputable def coordCell (q : ℕ) (j : Fin q) : Set ℝ :=
  if j.val + 1 = q then Set.Icc ((j : ℝ) / q) 1
  else Set.Ico ((j : ℝ) / q) (((j : ℝ) + 1) / q)

private lemma measurableSet_coordCell (q : ℕ) (j : Fin q) : MeasurableSet (coordCell q j) := by
  by_cases h : j.val + 1 = q
  · simp [coordCell, h, measurableSet_Icc]
  · simp [coordCell, h, measurableSet_Ico]

private lemma coordCell_subset_Icc {q : ℕ} (hq : 0 < q) (j : Fin q) :
    coordCell q j ⊆ Set.Icc (0 : ℝ) 1 := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  intro x hx
  by_cases h : j.val + 1 = q
  · simp only [coordCell, h, ↓reduceIte, Set.mem_Icc] at hx
    exact ⟨le_trans (by positivity) hx.1, hx.2⟩
  · simp only [coordCell, h, ↓reduceIte, Set.mem_Ico] at hx
    have hj1 : (j : ℝ) + 1 ≤ q := by
      have : j.val + 1 ≤ q := j.isLt
      exact_mod_cast this
    refine ⟨le_trans (by positivity) hx.1, hx.2.le.trans ?_⟩
    rw [div_le_one hqpos]
    exact hj1

private lemma gridIndex_eq_iff (q : ℕ) (hq : 0 < q) (j : Fin q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gridIndex q hq x = j ↔ x ∈ coordCell q j := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqx_nonneg : 0 ≤ (q : ℝ) * x := mul_nonneg hqpos.le hx.1
  by_cases hj : j.val + 1 = q
  · simp only [coordCell, hj, ↓reduceIte, Set.mem_Icc]
    have hj_eq : j.val = q - 1 := by omega
    constructor
    · intro hidx
      have hval : min (q - 1) ⌊(q : ℝ) * x⌋₊ = q - 1 := by
        have := congrArg Fin.val hidx
        simpa [gridIndex, hj_eq] using this
      have hge : q - 1 ≤ ⌊(q : ℝ) * x⌋₊ := (min_eq_left_iff.mp hval)
      have hge_real : (j : ℝ) ≤ (⌊(q : ℝ) * x⌋₊ : ℝ) := by
        exact_mod_cast (hj_eq ▸ hge)
      have hle_qx : (j : ℝ) ≤ (q : ℝ) * x := hge_real.trans (Nat.floor_le hqx_nonneg)
      exact ⟨(div_le_iff₀ hqpos).mpr (by linarith), hx.2⟩
    · intro hxcell
      ext
      have hqx_ge : (q - 1 : ℕ) ≤ ⌊(q : ℝ) * x⌋₊ := by
        have hqx1 : (j : ℝ) ≤ (q : ℝ) * x := by
          have := (div_le_iff₀ hqpos).mp hxcell.1
          linarith
        have hge_j : j.val ≤ ⌊(q : ℝ) * x⌋₊ := (Nat.le_floor_iff hqx_nonneg).mpr hqx1
        omega
      simp [gridIndex, min_eq_left hqx_ge, hj_eq]
  · simp only [coordCell, hj, ↓reduceIte, Set.mem_Ico]
    have hj_lt : j.val < q - 1 := by omega
    constructor
    · intro hidx
      have hval : min (q - 1) ⌊(q : ℝ) * x⌋₊ = j.val := congrArg Fin.val hidx
      have hfl_eq : ⌊(q : ℝ) * x⌋₊ = j.val := by
        rcases le_or_gt (q - 1) ⌊(q : ℝ) * x⌋₊ with h | h
        · rw [min_eq_left h] at hval; omega
        · rw [min_eq_right h.le] at hval; exact hval
      have h1 : (j : ℝ) ≤ (q : ℝ) * x := by
        have : (j : ℝ) ≤ (⌊(q : ℝ) * x⌋₊ : ℝ) := by exact_mod_cast hfl_eq.symm.le
        exact this.trans (Nat.floor_le hqx_nonneg)
      have h2 : (q : ℝ) * x < (j : ℝ) + 1 := by
        have := Nat.lt_floor_add_one ((q : ℝ) * x)
        rwa [hfl_eq] at this
      exact ⟨(div_le_iff₀ hqpos).mpr (by linarith), (lt_div_iff₀ hqpos).mpr (by linarith)⟩
    · intro hxcell
      ext
      have h1 : (j : ℝ) ≤ (q : ℝ) * x := by
        have := (div_le_iff₀ hqpos).mp hxcell.1
        linarith
      have h2 : (q : ℝ) * x < (j : ℝ) + 1 := by
        have := (lt_div_iff₀ hqpos).mp hxcell.2
        linarith
      have hfl_eq : ⌊(q : ℝ) * x⌋₊ = j.val :=
        (Nat.floor_eq_iff hqx_nonneg).mpr ⟨h1, h2⟩
      simp [gridIndex, hfl_eq, min_eq_right hj_lt.le]

private lemma unitVol_coordCell (q : ℕ) (hq : 0 < q) (j : Fin q) :
    unitVol (coordCell q j) = (q : ℝ≥0∞)⁻¹ := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [unitVol, Measure.restrict_apply (measurableSet_coordCell q j),
    Set.inter_eq_left.mpr (coordCell_subset_Icc hq j)]
  have hvol : volume (coordCell q j) = ENNReal.ofReal (1 / (q : ℝ)) := by
    by_cases hj : j.val + 1 = q
    · simp only [coordCell, hj, ↓reduceIte, Real.volume_Icc]
      congr 1
      have hjq : (j : ℝ) + 1 = q := by exact_mod_cast hj
      field_simp [hqpos.ne']
      linarith
    · simp only [coordCell, hj, ↓reduceIte, Real.volume_Ico]
      congr 1
      field_simp [hqpos.ne']
      ring
  rw [hvol, one_div, ENNReal.ofReal_inv_of_pos hqpos, ENNReal.ofReal_natCast]

private noncomputable def gridCell {n q : ℕ} (a : Grid n q) : Set (Sample n) :=
  Set.univ.pi (fun c => coordCell q (a c))

private lemma measurableSet_gridCell {n q : ℕ} (a : Grid n q) :
    MeasurableSet (gridCell a) :=
  MeasurableSet.univ_pi fun c => measurableSet_coordCell q (a c)

private lemma gridCell_subset_Q {n q : ℕ} (hq : 0 < q) (a : Grid n q) :
    gridCell a ⊆ Q n := fun _ hx c hc => coordCell_subset_Icc hq (a c) (hx c hc)

private lemma encode_eq_iff {n q : ℕ} (hq : 0 < q) (a : Grid n q) {x : Sample n} (hx : x ∈ Q n) :
    encode q hq x = a ↔ x ∈ gridCell a := by
  constructor
  · intro h c _
    have hxc : x c ∈ Set.Icc (0 : ℝ) 1 := hx c (Set.mem_univ c)
    rw [← gridIndex_eq_iff q hq (a c) hxc]
    exact congrFun h c
  · intro h
    funext c
    have hxc : x c ∈ Set.Icc (0 : ℝ) 1 := hx c (Set.mem_univ c)
    exact (gridIndex_eq_iff q hq (a c) hxc).mpr (h c (Set.mem_univ c))

private lemma gridCell_pairwise_disjoint (n q : ℕ) (hq : 0 < q) :
    Pairwise (fun a b : Grid n q => Disjoint (gridCell a) (gridCell b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hxQ : x ∈ Q n := gridCell_subset_Q hq a hxa
  have ha := (encode_eq_iff hq a hxQ).mpr hxa
  have hb := (encode_eq_iff hq b hxQ).mpr hxb
  exact hab (ha.symm.trans hb)

private lemma cube_gridCell {n q : ℕ} (hq : 0 < q) (a : Grid n q) :
    cube n (gridCell a) = (Fintype.card (Grid n q) : ℝ≥0∞)⁻¹ := by
  change Measure.pi (fun _ : Coordinates n => unitVol) (Set.univ.pi fun c => coordCell q (a c)) = _
  rw [Measure.pi_pi]
  simp_rw [unitVol_coordCell q hq]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow, ← Nat.cast_pow]
  conv_lhs => rw [← Fintype.card_fin q, ← Fintype.card_fun]

end OMA.P_mo_402676

theorem OMA.solution : type_of% @OMA.S_mo_402676.main := by
  intro n k q hn hk hq
  dsimp only
  let μ := OMA.S_mo_402676.cube n
  let X := OMA.S_mo_402676.distanceOrder (n := n) k
  let m := ∫ x, X x ∂μ
  let ε := Real.sqrt 2 / q
  have := OMA.P_mo_402676.cube_isProb n
  have hpart1 : ∀ x : OMA.S_mo_402676.Sample n,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      |X x - X (OMA.S_mo_402676.centers (OMA.S_mo_402676.encode q hq x))| ≤ ε := by
    intro x hx
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hcoord : ∀ c, |x c - OMA.S_mo_402676.centers (OMA.S_mo_402676.encode q hq x) c| ≤
        1 / (2 * q) := fun c => by
      simpa [OMA.S_mo_402676.centers, OMA.S_mo_402676.encode] using
        OMA.P_mo_402676.gridIndex_approx hq (hx c)
    have hbound := OMA.P_mo_402676.distanceOrder_abs_sub_le hk x
      (OMA.S_mo_402676.centers (OMA.S_mo_402676.encode q hq x)) (by positivity) hcoord
    refine hbound.trans_eq ?_
    change 2 * Real.sqrt 2 * (1 / (2 * (q : ℝ))) = Real.sqrt 2 / q
    field_simp [hqpos.ne']
  let Y : OMA.S_mo_402676.Sample n → ℝ :=
    fun x => X (OMA.S_mo_402676.centers (OMA.S_mo_402676.encode q hq x))
  let F : OMA.S_mo_402676.Sample n → ℝ := fun x =>
    ∑ a : OMA.S_mo_402676.Grid n q,
      (OMA.P_mo_402676.gridCell a).indicator (fun _ => X (OMA.S_mo_402676.centers a)) x
  have hYF_ae : Y =ᵐ[μ] F := by
    filter_upwards [OMA.P_mo_402676.ae_mem_Q n] with x hx
    have ha := (OMA.P_mo_402676.encode_eq_iff hq (OMA.S_mo_402676.encode q hq x) hx).mp rfl
    have hsum : F x = X (OMA.S_mo_402676.centers (OMA.S_mo_402676.encode q hq x)) := by
      dsimp only [F]
      rw [Finset.sum_eq_single (OMA.S_mo_402676.encode q hq x)]
      · simp [Set.indicator_of_mem ha]
      · intro b _ hb
        have hnb : x ∉ OMA.P_mo_402676.gridCell b := by
          intro hxb
          exact hb ((OMA.P_mo_402676.encode_eq_iff hq b hx).mpr hxb).symm
        simp [Set.indicator_of_notMem hnb]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    exact hsum.symm
  have hF_int : MeasureTheory.Integrable F μ := by
    refine MeasureTheory.integrable_finsetSum _ fun a _ => ?_
    exact (MeasureTheory.integrable_indicator_iff
      (OMA.P_mo_402676.measurableSet_gridCell a)).mpr
      (MeasureTheory.integrableOn_const (hs := measure_ne_top μ _))
  have hY_int : MeasureTheory.Integrable Y μ := hF_int.congr hYF_ae.symm
  have hY_integral : ∫ x, Y x ∂μ = OMA.S_mo_402676.gridMean n k q := by
    rw [MeasureTheory.integral_congr_ae hYF_ae]
    rw [MeasureTheory.integral_finsetSum _ fun a _ =>
      (MeasureTheory.integrable_indicator_iff
        (OMA.P_mo_402676.measurableSet_gridCell a)).mpr
        (MeasureTheory.integrableOn_const (hs := measure_ne_top μ _))]
    have hterm : ∀ a : OMA.S_mo_402676.Grid n q,
        ∫ x, (OMA.P_mo_402676.gridCell a).indicator
          (fun _ => X (OMA.S_mo_402676.centers a)) x ∂μ =
          (Fintype.card (OMA.S_mo_402676.Grid n q) : ℝ)⁻¹ *
            X (OMA.S_mo_402676.centers a) := by
      intro a
      rw [MeasureTheory.integral_indicator (OMA.P_mo_402676.measurableSet_gridCell a),
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      congr 1
      rw [OMA.P_mo_402676.cube_gridCell hq a, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hterm]
    rw [← Finset.mul_sum, OMA.S_mo_402676.gridMean, div_eq_inv_mul]
  have hX_aesm : MeasureTheory.AEStronglyMeasurable X μ :=
    (OMA.P_mo_402676.continuous_distanceOrder hk).aestronglyMeasurable
  have hXY_bound : ∀ᵐ x ∂μ, ‖X x - Y x‖ ≤ ε := by
    filter_upwards [OMA.P_mo_402676.ae_mem_Q n] with x hx
    exact hpart1 x fun c => hx c (Set.mem_univ c)
  have hXY_int : MeasureTheory.Integrable (fun x => X x - Y x) μ := by
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const ε)
      (hX_aesm.sub hY_int.aestronglyMeasurable) hXY_bound
  have hX_int : MeasureTheory.Integrable X μ :=
    (hXY_int.add hY_int).congr (Filter.Eventually.of_forall fun x => sub_add_cancel (X x) (Y x))
  have hpart2 : |m - OMA.S_mo_402676.gridMean n k q| ≤ ε := by
    change |∫ x, X x ∂μ - OMA.S_mo_402676.gridMean n k q| ≤ ε
    rw [← hY_integral, ← MeasureTheory.integral_sub hX_int hY_int]
    have hnorm : ‖∫ x, X x - Y x ∂μ‖ ≤ ∫ x, ‖X x - Y x‖ ∂μ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hint_le : ∫ x, ‖X x - Y x‖ ∂μ ≤ ∫ _ : OMA.S_mo_402676.Sample n, ε ∂μ :=
      MeasureTheory.integral_mono_ae hXY_int.norm (MeasureTheory.integrable_const ε) hXY_bound
    have hconst : ∫ _ : OMA.S_mo_402676.Sample n, ε ∂μ = ε := by
      simp [MeasureTheory.integral_const, Measure.real]
    exact hnorm.trans (hint_le.trans_eq hconst)
  refine ⟨hpart1, hpart2, fun t => ?_⟩
  let S : ℝ → Finset (OMA.S_mo_402676.Grid n q) := fun s =>
    Finset.univ.filter fun a : OMA.S_mo_402676.Grid n q =>
      s ≤ |X (OMA.S_mo_402676.centers a) - OMA.S_mo_402676.gridMean n k q|
  let U : ℝ → Set (OMA.S_mo_402676.Sample n) := fun s =>
    ⋃ a ∈ S s, OMA.P_mo_402676.gridCell a
  have hU_meas : ∀ s : ℝ, μ (U s) = OMA.S_mo_402676.gridTail n k q s := by
    intro s
    rw [measure_biUnion_finset
      (fun a _ b _ hab => OMA.P_mo_402676.gridCell_pairwise_disjoint n q hq hab)
      (fun a _ => OMA.P_mo_402676.measurableSet_gridCell a)]
    dsimp only [μ]
    simp_rw [OMA.P_mo_402676.cube_gridCell hq]
    rw [Finset.sum_const, nsmul_eq_mul, OMA.S_mo_402676.gridTail, div_eq_mul_inv]
  constructor
  · rw [← hU_meas (t + 2 * ε)]
    refine measure_mono fun x hx => ?_
    simp only [U, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨a, haS, hxa⟩
    have hxQ : x ∈ OMA.P_mo_402676.Q n := OMA.P_mo_402676.gridCell_subset_Q hq a hxa
    have henc : OMA.S_mo_402676.encode q hq x = a :=
      (OMA.P_mo_402676.encode_eq_iff hq a hxQ).mpr hxa
    have hx_diff : |X x - X (OMA.S_mo_402676.centers a)| ≤ ε := by
      rw [← henc]
      exact hpart1 x fun c => hxQ c (Set.mem_univ c)
    have ha_val : t + 2 * ε ≤ |X (OMA.S_mo_402676.centers a) - OMA.S_mo_402676.gridMean n k q| :=
      (Finset.mem_filter.mp haS).2
    have htri : |X (OMA.S_mo_402676.centers a) - OMA.S_mo_402676.gridMean n k q| ≤
        |X x - X (OMA.S_mo_402676.centers a)| + |X x - m| +
          |m - OMA.S_mo_402676.gridMean n k q| := by
      have h1 := abs_sub_le (X (OMA.S_mo_402676.centers a)) (X x) (OMA.S_mo_402676.gridMean n k q)
      have h2 := abs_sub_le (X x) m (OMA.S_mo_402676.gridMean n k q)
      rw [abs_sub_comm (X (OMA.S_mo_402676.centers a)) (X x)] at h1
      linarith
    simp only [Set.mem_ofPred_eq]
    linarith
  · have hsub : {x : OMA.S_mo_402676.Sample n | t ≤ |X x - m|} ⊆
        U (t - 2 * ε) ∪ (OMA.P_mo_402676.Q n)ᶜ := by
      intro x hx
      by_cases hxQ : x ∈ OMA.P_mo_402676.Q n
      · refine Or.inl ?_
        let a := OMA.S_mo_402676.encode q hq x
        have hxa : x ∈ OMA.P_mo_402676.gridCell a :=
          (OMA.P_mo_402676.encode_eq_iff hq a hxQ).mp rfl
        have hx_diff : |X x - X (OMA.S_mo_402676.centers a)| ≤ ε :=
          hpart1 x fun c => hxQ c (Set.mem_univ c)
        have htri : |X x - m| ≤
            |X x - X (OMA.S_mo_402676.centers a)| +
              |X (OMA.S_mo_402676.centers a) - OMA.S_mo_402676.gridMean n k q| +
              |m - OMA.S_mo_402676.gridMean n k q| := by
          have h1 := abs_sub_le (X x) (X (OMA.S_mo_402676.centers a)) m
          have h2 := abs_sub_le (X (OMA.S_mo_402676.centers a)) (OMA.S_mo_402676.gridMean n k q) m
          rw [abs_sub_comm (OMA.S_mo_402676.gridMean n k q) m] at h2
          linarith
        have ha_val : t - 2 * ε ≤
            |X (OMA.S_mo_402676.centers a) - OMA.S_mo_402676.gridMean n k q| := by
          simp only [Set.mem_ofPred_eq] at hx
          linarith
        simp only [U, Set.mem_iUnion, exists_prop]
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_val⟩, hxa⟩
      · exact Or.inr hxQ
    calc
      μ {x : OMA.S_mo_402676.Sample n | t ≤ |X x - m|}
        ≤ μ (U (t - 2 * ε) ∪ (OMA.P_mo_402676.Q n)ᶜ) := measure_mono hsub
      _ ≤ μ (U (t - 2 * ε)) + μ (OMA.P_mo_402676.Q n)ᶜ := measure_union_le _ _
      _ = OMA.S_mo_402676.gridTail n k q (t - 2 * ε) := by
          rw [hU_meas, OMA.P_mo_402676.cube_Q_compl n, add_zero]
