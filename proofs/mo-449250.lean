import OMAStatements.S_mo_449250
import Mathlib

/-!
Proof of the Number Master optimal road-number law theorem:
1. Rounding any real draw via `roundLevel n` to `{1, ..., 2^n}` does not decrease `play`
   along any valid trajectory starting from wealth `1`, so any Borel probability measure `P`
   has `expectedScore two n P ≤ objective two n (pushSimplex n P)`.
2. The induced `roadLaw n p` on `{1, ..., 2^n}` has `expectedScore two n (roadLaw n p) =
   objective two n p`.
3. Continuity of the multilinear polynomial `objective two n` on the compact standard simplex
   yields a maximizer `pStar`, which is globally optimal over all Borel probability measures
   and establishes the equivalence of discrete and Borel optimality.
4. L1 product sensitivity `2 * n * 2^n * ∑ |p i - q i|` combined with remainder rounding of
   `pStar` onto `countGrid (Level n) K` yields the `2 * n * 4^n / K` grid approximation bound.
-/

namespace OMA.P_mo_449250

open MeasureTheory Finset

private lemma roundLevel_denom (n : ℕ) (i : OMA.S_mo_449250.Level n) :
    OMA.S_mo_449250.roundLevel n (OMA.S_mo_449250.denom n i : ℝ) = i := by
  apply Fin.ext
  change min (⌈((i.val + 1 : ℕ) : ℝ)⌉₊ - 1) (2 ^ n - 1) = i.val
  rw [Nat.ceil_natCast]
  have hi : i.val < 2 ^ n := i.isLt
  omega

private lemma denom_pos (n : ℕ) (i : OMA.S_mo_449250.Level n) :
    1 ≤ OMA.S_mo_449250.denom n i := by
  change 1 ≤ i.val + 1
  omega

private lemma denom_le (n : ℕ) (i : OMA.S_mo_449250.Level n) :
    OMA.S_mo_449250.denom n i ≤ 2 ^ n := by
  change i.val + 1 ≤ 2 ^ n
  exact i.isLt

private lemma round_affordable {n m : ℕ} {a : ℝ} (hm1 : 1 ≤ m) (hmn : m < 2 ^ n)
    (ha : a ≤ (m : ℝ)) :
    a ≤ (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a) : ℝ) ∧
      (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a) : ℝ) ≤ (m : ℝ) := by
  by_cases ha1 : a ≤ 1
  · have hc : ⌈a⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using ha1)
    have hval : (OMA.S_mo_449250.roundLevel n a).val = 0 := by
      change min (⌈a⌉₊ - 1) (2 ^ n - 1) = 0
      omega
    have hden : OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a) = 1 := by
      change (OMA.S_mo_449250.roundLevel n a).val + 1 = 1
      omega
    rw [hden]
    refine ⟨by simpa using ha1, ?_⟩
    exact_mod_cast hm1
  · have ha1_lt : 1 < a := lt_of_not_ge ha1
    have hc_ge1 : 1 ≤ ⌈a⌉₊ := by
      by_contra hlt
      have h0 : ⌈a⌉₊ = 0 := by omega
      have hle0 : a ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith
    have hc_le : ⌈a⌉₊ ≤ m := Nat.ceil_le.mpr ha
    have hval : (OMA.S_mo_449250.roundLevel n a).val = ⌈a⌉₊ - 1 := by
      change min (⌈a⌉₊ - 1) (2 ^ n - 1) = ⌈a⌉₊ - 1
      omega
    have hden : OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a) = ⌈a⌉₊ := by
      change (OMA.S_mo_449250.roundLevel n a).val + 1 = ⌈a⌉₊
      omega
    rw [hden]
    refine ⟨Nat.le_ceil a, ?_⟩
    exact_mod_cast hc_le

private lemma play_nonneg : ∀ (k : ℕ) (x : ℝ) (v : Fin k → ℝ × ℝ),
    0 ≤ x → (∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2) → 0 ≤ OMA.S_mo_449250.play k x v
  | 0, x, _, hx, _ => hx
  | k + 1, x, v, hx, hv => by
    dsimp [OMA.S_mo_449250.play, OMA.S_mo_449250.pick]
    split_ifs with ha hb hb2
    · exact play_nonneg k (x + max (v 0).1 (v 0).2) (fun i => v i.succ)
        (add_nonneg hx (le_trans (hv 0).1 (le_max_left _ _))) (fun i => hv i.succ)
    · exact play_nonneg k (x + (v 0).1) (fun i => v i.succ)
        (add_nonneg hx (hv 0).1) (fun i => hv i.succ)
    · exact play_nonneg k (x + (v 0).2) (fun i => v i.succ)
        (add_nonneg hx (hv 0).2) (fun i => hv i.succ)
    · exact le_rfl

private lemma play_le_max_pow : ∀ (k : ℕ) (x : ℝ) (v : Fin k → ℝ × ℝ),
    OMA.S_mo_449250.play k x v ≤ max x 0 * (2 : ℝ) ^ k
  | 0, x, _ => by
    dsimp [OMA.S_mo_449250.play]
    simp [le_max_left x 0]
  | k + 1, x, v => by
    dsimp [OMA.S_mo_449250.play, OMA.S_mo_449250.pick]
    split_ifs with ha hb hb2
    · have hc : max (v 0).1 (v 0).2 ≤ x := max_le ha hb
      have hmax : max (x + max (v 0).1 (v 0).2) 0 ≤ 2 * max x 0 := by
        apply max_le
        · linarith [le_max_left x 0]
        · exact mul_nonneg (by norm_num) (le_max_right x 0)
      calc
        OMA.S_mo_449250.play k (x + max (v 0).1 (v 0).2) (fun i => v i.succ)
            ≤ max (x + max (v 0).1 (v 0).2) 0 * (2 : ℝ) ^ k := play_le_max_pow k _ _
        _ ≤ (2 * max x 0) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hmax (by positivity)
        _ = max x 0 * (2 : ℝ) ^ (k + 1) := by ring
    · have hmax : max (x + (v 0).1) 0 ≤ 2 * max x 0 := by
        apply max_le
        · linarith [le_max_left x 0]
        · exact mul_nonneg (by norm_num) (le_max_right x 0)
      calc
        OMA.S_mo_449250.play k (x + (v 0).1) (fun i => v i.succ)
            ≤ max (x + (v 0).1) 0 * (2 : ℝ) ^ k := play_le_max_pow k _ _
        _ ≤ (2 * max x 0) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hmax (by positivity)
        _ = max x 0 * (2 : ℝ) ^ (k + 1) := by ring
    · have hmax : max (x + (v 0).2) 0 ≤ 2 * max x 0 := by
        apply max_le
        · linarith [le_max_left x 0]
        · exact mul_nonneg (by norm_num) (le_max_right x 0)
      calc
        OMA.S_mo_449250.play k (x + (v 0).2) (fun i => v i.succ)
            ≤ max (x + (v 0).2) 0 * (2 : ℝ) ^ k := play_le_max_pow k _ _
        _ ≤ (2 * max x 0) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hmax (by positivity)
        _ = max x 0 * (2 : ℝ) ^ (k + 1) := by ring
    · positivity

private lemma discreteScore_bounds (two : Bool) (n : ℕ) (v : Fin (2 * n) → OMA.S_mo_449250.Level n) :
    0 ≤ OMA.S_mo_449250.discreteScore two n v ∧
      OMA.S_mo_449250.discreteScore two n v ≤ (2 : ℝ) ^ n := by
  refine ⟨?_, ?_⟩
  · apply play_nonneg
    · exact zero_le_one
    · intro i
      dsimp [OMA.S_mo_449250.layers]
      split_ifs
      all_goals exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  · have h := play_le_max_pow n 1 (OMA.S_mo_449250.layers two n (fun i => (OMA.S_mo_449250.denom n (v i) : ℝ)))
    simpa [OMA.S_mo_449250.discreteScore, OMA.S_mo_449250.score] using h

private lemma pick_round_step {n m : ℕ} {x a b c : ℝ} (hm1 : 1 ≤ m) (hmn : m < 2 ^ n)
    (hx : x ≤ (m : ℝ)) (hpick : OMA.S_mo_449250.pick x a b = some c) :
    ∃ d : ℕ,
      OMA.S_mo_449250.pick (m : ℝ)
        (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a) : ℝ)
        (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n b) : ℝ) = some (d : ℝ) ∧
      c ≤ (d : ℝ) ∧ d ≤ m := by
  let a' : ℕ := OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n a)
  let b' : ℕ := OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n b)
  change ∃ d : ℕ, OMA.S_mo_449250.pick (m : ℝ) (a' : ℝ) (b' : ℝ) = some (d : ℝ) ∧ c ≤ (d : ℝ) ∧ d ≤ m
  dsimp [OMA.S_mo_449250.pick] at hpick ⊢
  split_ifs at hpick with hax hbx hbx2
  · cases hpick
    obtain ⟨ha1, ha2⟩ := round_affordable hm1 hmn (hax.trans hx)
    obtain ⟨hb1, hb2⟩ := round_affordable hm1 hmn (hbx.trans hx)
    have ha'_le : (a' : ℝ) ≤ (m : ℝ) := ha2
    have hb'_le : (b' : ℝ) ≤ (m : ℝ) := hb2
    rw [if_pos ha'_le, if_pos hb'_le]
    refine ⟨max a' b', ?_, ?_, ?_⟩
    · simp [Nat.cast_max]
    · exact max_le (le_trans ha1 (by exact_mod_cast le_max_left a' b'))
        (le_trans hb1 (by exact_mod_cast le_max_right a' b'))
    · exact max_le (by exact_mod_cast ha2) (by exact_mod_cast hb2)
  · cases hpick
    obtain ⟨ha1, ha2⟩ := round_affordable hm1 hmn (hax.trans hx)
    rw [if_pos ha2]
    split_ifs with hb'
    · refine ⟨max a' b', by simp [Nat.cast_max], ?_, ?_⟩
      · exact ha1.trans (by exact_mod_cast le_max_left a' b')
      · exact max_le (by exact_mod_cast ha2) (by exact_mod_cast hb')
    · exact ⟨a', rfl, ha1, by exact_mod_cast ha2⟩
  · cases hpick
    obtain ⟨hb1, hb2⟩ := round_affordable hm1 hmn (hbx2.trans hx)
    by_cases ha' : (a' : ℝ) ≤ (m : ℝ)
    · rw [if_pos ha', if_pos hb2]
      refine ⟨max a' b', by simp [Nat.cast_max], ?_, ?_⟩
      · exact hb1.trans (by exact_mod_cast le_max_right a' b')
      · exact max_le (by exact_mod_cast ha') (by exact_mod_cast hb2)
    · rw [if_neg ha', if_pos hb2]
      exact ⟨b', rfl, hb1, by exact_mod_cast hb2⟩

private lemma play_le_play_round (n : ℕ) : ∀ (k : ℕ) (x : ℝ) (m : ℕ) (v : Fin k → ℝ × ℝ),
    1 ≤ m → m * 2 ^ k ≤ 2 ^ n → x ≤ (m : ℝ) →
    OMA.S_mo_449250.play k x v ≤
      OMA.S_mo_449250.play k (m : ℝ)
        (fun i => ((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).1) : ℝ),
                   (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).2) : ℝ)))
  | 0, x, m, _, _, _, hx => hx
  | k + 1, x, m, v, hm1, hm2, hx => by
    have hmn : m < 2 ^ n := by
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have hmul : m * 2 ≤ m * 2 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left m (by nlinarith)
      omega
    dsimp [OMA.S_mo_449250.play]
    cases hpick : OMA.S_mo_449250.pick x (v 0).1 (v 0).2 with
    | none =>
      change 0 ≤ OMA.S_mo_449250.play (k + 1) (m : ℝ)
        (fun i => ((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).1) : ℝ),
                   (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).2) : ℝ)))
      refine play_nonneg (k + 1) (m : ℝ) _ (Nat.cast_nonneg _) (fun _ => ?_)
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    | some c =>
      obtain ⟨d, hd_pick, hcd, hdm⟩ := pick_round_step hm1 hmn hx hpick
      rw [hd_pick]
      have hmd1 : 1 ≤ m + d := by omega
      have hmd2 : (m + d) * 2 ^ k ≤ 2 ^ n := by
        calc
          (m + d) * 2 ^ k ≤ (m + m) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          _ = m * 2 ^ (k + 1) := by rw [pow_succ']; ring
          _ ≤ 2 ^ n := hm2
      have hxc : x + c ≤ ((m + d : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        linarith
      change OMA.S_mo_449250.play k (x + c) (fun i => v i.succ) ≤
        OMA.S_mo_449250.play k ((m : ℝ) + (d : ℝ))
          (fun i => ((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i.succ).1) : ℝ),
                     (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i.succ).2) : ℝ)))
      rw [← Nat.cast_add]
      exact play_le_play_round n k (x + c) (m + d) (fun i => v i.succ) hmd1 hmd2 hxc

private lemma score_le_discreteScore_round (two : Bool) (n : ℕ) (v : Fin (2 * n) → ℝ) :
    OMA.S_mo_449250.score two n v ≤
      OMA.S_mo_449250.discreteScore two n (fun i => OMA.S_mo_449250.roundLevel n (v i)) := by
  have h := play_le_play_round n n 1 1 (OMA.S_mo_449250.layers two n v)
    le_rfl (by simp) (by norm_num)
  have h_layers :
      (fun i =>
        ((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (OMA.S_mo_449250.layers two n v i).1) : ℝ),
         (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (OMA.S_mo_449250.layers two n v i).2) : ℝ))) =
      OMA.S_mo_449250.layers two n (fun i => (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i)) : ℝ)) := by
    ext i
    dsimp [OMA.S_mo_449250.layers]
    cases two <;> rfl
  rw [h_layers] at h
  simpa [OMA.S_mo_449250.score, OMA.S_mo_449250.discreteScore] using h

private def levelSet (n : ℕ) (i : OMA.S_mo_449250.Level n) : Set ℝ :=
  OMA.S_mo_449250.roundLevel n ⁻¹' {i}

private lemma measurableSet_levelSet (n : ℕ) (i : OMA.S_mo_449250.Level n) :
    MeasurableSet (levelSet n i) := by
  have hset : levelSet n i = (fun x : ℝ => min (⌈x⌉₊ - 1) (2 ^ n - 1)) ⁻¹' {i.val} := by
    ext x
    simp [levelSet, OMA.S_mo_449250.roundLevel, Fin.ext_iff]
  rw [hset]
  have hm_ceil : Measurable (fun x : ℝ => ⌈x⌉₊) := measurable_id.nat_ceil
  have hm_post : Measurable (fun k : ℕ => min (k - 1) (2 ^ n - 1)) := measurable_of_countable _
  exact (hm_post.comp hm_ceil) (MeasurableSet.singleton i.val)

private noncomputable def pushSimplex (n : ℕ) (P : Measure ℝ) : OMA.S_mo_449250.Level n → ℝ :=
  fun i => P.real (levelSet n i)

private lemma simplex_pushSimplex (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    OMA.S_mo_449250.simplex (pushSimplex n P) := by
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (OMA.S_mo_449250.Level n)) (levelSet n) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (OMA.S_mo_449250.Level n)), levelSet n i) = Set.univ := by
    ext x
    simp [levelSet]
  have hsum_enn : ∑ i : OMA.S_mo_449250.Level n, P (levelSet n i) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun i _ => measurableSet_levelSet n i), hunion, measure_univ]
  have hne_top : ∀ i ∈ (Finset.univ : Finset (OMA.S_mo_449250.Level n)), P (levelSet n i) ≠ ⊤ :=
    fun i _ => measure_ne_top P _
  calc
    ∑ i : OMA.S_mo_449250.Level n, P.real (levelSet n i)
        = (∑ i : OMA.S_mo_449250.Level n, P (levelSet n i)).toReal :=
      (ENNReal.toReal_sum hne_top).symm
    _ = (1 : ENNReal).toReal := by rw [hsum_enn]
    _ = 1 := ENNReal.toReal_one

private lemma integral_discreteScore_round (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    Integrable (fun v : Fin (2 * n) → ℝ =>
      OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j)))
      (Measure.pi (fun _ => P)) ∧
    (∫ v : Fin (2 * n) → ℝ,
      OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j))
        ∂Measure.pi (fun _ => P)) =
      OMA.S_mo_449250.objective two n (pushSimplex n P) := by
  let box : (Fin (2 * n) → OMA.S_mo_449250.Level n) → Set (Fin (2 * n) → ℝ) :=
    fun u => Set.univ.pi (fun j => levelSet n (u j))
  have hbox_meas : ∀ u, MeasurableSet (box u) := fun u =>
    MeasurableSet.univ_pi (fun j => measurableSet_levelSet n (u j))
  have h_eq : (fun v : Fin (2 * n) → ℝ =>
      OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j))) =
      fun v => ∑ u : Fin (2 * n) → OMA.S_mo_449250.Level n,
        (box u).indicator (fun _ => OMA.S_mo_449250.discreteScore two n u) v := by
    ext v
    symm
    have hmem : v ∈ box (fun j => OMA.S_mo_449250.roundLevel n (v j)) := fun j _ => rfl
    refine (Finset.sum_eq_single
      (f := fun u : Fin (2 * n) → OMA.S_mo_449250.Level n =>
        (box u).indicator (fun _ => OMA.S_mo_449250.discreteScore two n u) v)
      (fun j => OMA.S_mo_449250.roundLevel n (v j)) ?_ ?_).trans
      (Set.indicator_of_mem hmem _)
    · intro u _ huv
      rw [Set.indicator_of_notMem]
      intro hv
      apply huv
      funext j
      exact (hv j (Set.mem_univ j)).symm
    · intro hmem'
      exact (hmem' (Finset.mem_univ _)).elim
  have h_int_each : ∀ u,
      Integrable ((box u).indicator (fun _ => OMA.S_mo_449250.discreteScore two n u))
        (Measure.pi (fun _ => P)) := fun u =>
    (integrable_const _).indicator (hbox_meas u)
  have h_int : Integrable (fun v : Fin (2 * n) → ℝ =>
      OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j)))
      (Measure.pi (fun _ => P)) := by
    rw [h_eq]
    exact integrable_finsetSum _ (fun u _ => h_int_each u)
  refine ⟨h_int, ?_⟩
  rw [h_eq, integral_finsetSum _ (fun u _ => h_int_each u)]
  dsimp [OMA.S_mo_449250.objective, OMA.S_mo_449250.iidYield, pushSimplex]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [integral_indicator_const _ (hbox_meas u), smul_eq_mul]
  congr 1
  dsimp [box]
  rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma expectedScore_le_objective_pushSimplex (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    OMA.S_mo_449250.expectedScore two n P ≤ OMA.S_mo_449250.objective two n (pushSimplex n P) := by
  obtain ⟨hInt_rhs, hEq_rhs⟩ := integral_discreteScore_round two n P
  by_cases hInt : Integrable (OMA.S_mo_449250.score two n) (Measure.pi (fun _ => P))
  · calc
      OMA.S_mo_449250.expectedScore two n P
          = ∫ v, OMA.S_mo_449250.score two n v ∂Measure.pi (fun _ => P) := rfl
      _ ≤ ∫ v, OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j))
            ∂Measure.pi (fun _ => P) :=
        integral_mono hInt hInt_rhs (score_le_discreteScore_round two n)
      _ = OMA.S_mo_449250.objective two n (pushSimplex n P) := hEq_rhs
  · have h0 : OMA.S_mo_449250.expectedScore two n P = 0 := integral_undef hInt
    rw [h0]
    dsimp [OMA.S_mo_449250.objective, OMA.S_mo_449250.iidYield]
    refine Finset.sum_nonneg (fun u _ => mul_nonneg
      (Finset.prod_nonneg (fun j _ => (simplex_pushSimplex n P).1 (u j)))
      (discreteScore_bounds two n u).1)

private lemma isProbabilityMeasure_roadLaw (n : ℕ) {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    IsProbabilityMeasure (OMA.S_mo_449250.roadLaw n p) := by
  refine ⟨?_⟩
  simp only [OMA.S_mo_449250.roadLaw, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

private lemma pushSimplex_roadLaw (n : ℕ) {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    pushSimplex n (OMA.S_mo_449250.roadLaw n p) = p := by
  ext j
  dsimp [pushSimplex, OMA.S_mo_449250.roadLaw]
  rw [Measure.real_def]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hsum : (∑ i : OMA.S_mo_449250.Level n,
      ENNReal.ofReal (p i) * Measure.dirac (OMA.S_mo_449250.denom n i : ℝ) (levelSet n j)) =
      ENNReal.ofReal (p j) := by
    have hj_mem : (OMA.S_mo_449250.denom n j : ℝ) ∈ levelSet n j := by
      simp [levelSet, roundLevel_denom]
    refine (Finset.sum_eq_single
      (f := fun i : OMA.S_mo_449250.Level n =>
        ENNReal.ofReal (p i) * Measure.dirac (OMA.S_mo_449250.denom n i : ℝ) (levelSet n j))
      j ?_ ?_).trans ?_
    · intro i _ hij
      rw [Measure.dirac_apply' _ (measurableSet_levelSet n j)]
      have hnot : (OMA.S_mo_449250.denom n i : ℝ) ∉ levelSet n j := by
        simp [levelSet, roundLevel_denom, hij]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
    · rw [Measure.dirac_apply' _ (measurableSet_levelSet n j),
        Set.indicator_of_mem hj_mem, Pi.one_apply, mul_one]
  rw [hsum, ENNReal.toReal_ofReal (hp.1 j)]

private lemma expectedScore_roadLaw (two : Bool) (n : ℕ) {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n p) =
      OMA.S_mo_449250.objective two n p := by
  have : IsProbabilityMeasure (OMA.S_mo_449250.roadLaw n p) := isProbabilityMeasure_roadLaw n hp
  let D : Set ℝ := Set.range (fun i : OMA.S_mo_449250.Level n => (OMA.S_mo_449250.denom n i : ℝ))
  have hD_meas : MeasurableSet D := (Set.finite_range _).measurableSet
  have hD_meas_road : OMA.S_mo_449250.roadLaw n p D = 1 := by
    simp only [OMA.S_mo_449250.roadLaw, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul]
    have hdir : ∀ i : OMA.S_mo_449250.Level n,
        Measure.dirac (OMA.S_mo_449250.denom n i : ℝ) D = 1 := fun i => by
      have hiD : (OMA.S_mo_449250.denom n i : ℝ) ∈ D := ⟨i, rfl⟩
      rw [Measure.dirac_apply' _ hD_meas, Set.indicator_of_mem hiD, Pi.one_apply]
    simp_rw [hdir, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]
  let Box : Set (Fin (2 * n) → ℝ) := Set.univ.pi (fun _ => D)
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi (fun _ => hD_meas)
  have hBox_one : Measure.pi (fun _ : Fin (2 * n) => OMA.S_mo_449250.roadLaw n p) Box = 1 := by
    rw [Measure.pi_pi]
    simp [hD_meas_road]
  have hae : OMA.S_mo_449250.score two n =ᵐ[Measure.pi (fun _ => OMA.S_mo_449250.roadLaw n p)]
      fun v => OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j)) := by
    have hcompl : Measure.pi (fun _ : Fin (2 * n) => OMA.S_mo_449250.roadLaw n p) Boxᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hBox_meas, hBox_one]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun v hv => ?_) hcompl
    intro hvBox
    apply hv
    have hv_eq : v = fun j => (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v j)) : ℝ) := by
      ext j
      obtain ⟨i, hi⟩ := hvBox j (Set.mem_univ j)
      rw [← hi, roundLevel_denom]
    conv_lhs => rw [hv_eq]
    rfl
  calc
    OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n p)
        = ∫ v, OMA.S_mo_449250.score two n v ∂Measure.pi (fun _ => OMA.S_mo_449250.roadLaw n p) := rfl
    _ = ∫ v, OMA.S_mo_449250.discreteScore two n (fun j => OMA.S_mo_449250.roundLevel n (v j))
          ∂Measure.pi (fun _ => OMA.S_mo_449250.roadLaw n p) := integral_congr_ae hae
    _ = OMA.S_mo_449250.objective two n (pushSimplex n (OMA.S_mo_449250.roadLaw n p)) :=
      (integral_discreteScore_round two n (OMA.S_mo_449250.roadLaw n p)).2
    _ = OMA.S_mo_449250.objective two n p := by rw [pushSimplex_roadLaw n hp]

private lemma continuous_objective (two : Bool) (n : ℕ) :
    Continuous (OMA.S_mo_449250.objective two n) := by
  unfold OMA.S_mo_449250.objective OMA.S_mo_449250.iidYield
  refine continuous_finsetSum _ (fun v _ => ?_)
  exact (continuous_finsetProd _ (fun i _ => continuous_apply (v i))).mul continuous_const

private lemma exists_simplex_maximizer (two : Bool) (n : ℕ) :
    ∃ p : OMA.S_mo_449250.Level n → ℝ, OMA.S_mo_449250.simplex p ∧
      ∀ q, OMA.S_mo_449250.simplex q →
        OMA.S_mo_449250.objective two n q ≤ OMA.S_mo_449250.objective two n p := by
  have hset : {p : OMA.S_mo_449250.Level n → ℝ | OMA.S_mo_449250.simplex p} =
      stdSimplex ℝ (OMA.S_mo_449250.Level n) := by
    ext p
    rfl
  let e0 : OMA.S_mo_449250.Level n := ⟨0, by positivity⟩
  have hne : (stdSimplex ℝ (OMA.S_mo_449250.Level n)).Nonempty := by
    refine ⟨fun i => if i = e0 then 1 else 0, ?_⟩
    refine ⟨fun i => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (isCompact_stdSimplex ℝ (OMA.S_mo_449250.Level n)).exists_isMaxOn hne
      (continuous_objective two n).continuousOn
  exact ⟨p, hp_mem, fun q hq => hp_max hq⟩

private lemma sum_prod_eq_one {α : Type*} [Fintype α] (k : ℕ) {p : α → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    ∑ v : Fin k → α, ∏ j, p (v j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) => p a)]
  simp [hp.2]

private lemma sum_abs_prod_sub_prod_le {α : Type*} [Fintype α] :
    ∀ (k : ℕ) {p q : α → ℝ}, OMA.S_mo_449250.simplex p → OMA.S_mo_449250.simplex q →
      ∑ v : Fin k → α, |∏ j, p (v j) - ∏ j, q (v j)| ≤ (k : ℝ) * ∑ i : α, |p i - q i|
  | 0, _, _, _, _ => by simp
  | k + 1, p, q, hp, hq => by
    have ih := sum_abs_prod_sub_prod_le k hp hq
    let e := (Fin.insertNthEquiv (fun _ : Fin (k + 1) => α) 0).symm
    rw [Fintype.sum_equiv e
      (fun v : Fin (k + 1) → α => |∏ j, p (v j) - ∏ j, q (v j)|)
      (fun x : α × (Fin k → α) => |p x.1 * (∏ j, p (x.2 j)) - q x.1 * (∏ j, q (x.2 j))|)
      (fun v => by
        dsimp [e]
        rw [Fin.prod_univ_succ (fun j => p (v j)), Fin.prod_univ_succ (fun j => q (v j))]
        simp [Fin.tail])]
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ u : Fin k → α, |p a * (∏ j, p (u j)) - q a * (∏ j, q (u j))|
          ≤ ∑ a : α, ∑ u : Fin k → α,
              (|p a - q a| * (∏ j, p (u j)) + q a * |∏ j, p (u j) - ∏ j, q (u j)|) := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun u _ => ?_))
        have hP : 0 ≤ ∏ j, p (u j) := Finset.prod_nonneg (fun j _ => hp.1 (u j))
        have hsplit : p a * (∏ j, p (u j)) - q a * (∏ j, q (u j)) =
            (p a - q a) * (∏ j, p (u j)) + q a * (∏ j, p (u j) - ∏ j, q (u j)) := by ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hP, abs_of_nonneg (hq.1 a)]
      _ = (∑ a : α, |p a - q a| * (∑ u : Fin k → α, ∏ j, p (u j))) +
            (∑ a : α, q a * (∑ u : Fin k → α, |∏ j, p (u j) - ∏ j, q (u j)|)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ a : α, |p a - q a|) + (∑ u : Fin k → α, |∏ j, p (u j) - ∏ j, q (u j)|) := by
        simp_rw [sum_prod_eq_one k hp, mul_one]
        rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ (∑ a : α, |p a - q a|) + (k : ℝ) * ∑ i : α, |p i - q i| :=
        add_le_add le_rfl ih
      _ = ((k + 1 : ℕ) : ℝ) * ∑ i : α, |p i - q i| := by
        push_cast
        ring

private lemma abs_iidYield_sub_le {α : Type*} [Fintype α] (k : ℕ) {p q : α → ℝ}
    {f : (Fin k → α) → ℝ} {B : ℝ} (hp : OMA.S_mo_449250.simplex p)
    (hq : OMA.S_mo_449250.simplex q) (hB : 0 ≤ B) (hf : ∀ v, |f v| ≤ B) :
    |OMA.S_mo_449250.iidYield k p f - OMA.S_mo_449250.iidYield k q f| ≤
      (k : ℝ) * B * ∑ i : α, |p i - q i| := by
  have hsub : OMA.S_mo_449250.iidYield k p f - OMA.S_mo_449250.iidYield k q f =
      ∑ v : Fin k → α, (∏ i, p (v i) - ∏ i, q (v i)) * f v := by
    dsimp [OMA.S_mo_449250.iidYield]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [hsub]
  calc
    |∑ v : Fin k → α, (∏ i, p (v i) - ∏ i, q (v i)) * f v|
        ≤ ∑ v : Fin k → α, |(∏ i, p (v i) - ∏ i, q (v i)) * f v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Fin k → α, |∏ i, p (v i) - ∏ i, q (v i)| * B := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf v) (abs_nonneg _)
    _ = (∑ v : Fin k → α, |∏ i, p (v i) - ∏ i, q (v i)|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ ((k : ℝ) * ∑ i : α, |p i - q i|) * B :=
      mul_le_mul_of_nonneg_right (sum_abs_prod_sub_prod_le k hp hq) hB
    _ = (k : ℝ) * B * ∑ i : α, |p i - q i| := by ring

private lemma simplex_gridLaw {α : Type*} [Fintype α] {K : ℕ} (hK : 0 < K)
    (d : OMA.S_mo_449250.countGrid α K) :
    OMA.S_mo_449250.simplex (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hK_pos.le, ?_⟩
  dsimp [OMA.S_mo_449250.gridLaw]
  rw [← Finset.sum_div, ← Nat.cast_sum, d.2]
  exact div_self hK_pos.ne'

private lemma exists_grid_approx {α : Type*} [Fintype α] [Nonempty α] (K : ℕ) (hK : 0 < K)
    {p : α → ℝ} (hp : OMA.S_mo_449250.simplex p) :
    ∃ d : OMA.S_mo_449250.countGrid α K,
      ∑ i : α, |p i - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) i| ≤
        (Fintype.card α : ℝ) / (K : ℝ) := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let a : α → ℕ := fun i => Nat.floor ((K : ℝ) * p i)
  have ha_le : ∀ i, (a i : ℝ) ≤ (K : ℝ) * p i := fun i =>
    Nat.floor_le (mul_nonneg hK_pos.le (hp.1 i))
  have ha_lt : ∀ i, (K : ℝ) * p i < (a i : ℝ) + 1 := fun i => Nat.lt_floor_add_one _
  have hsum_a_le : ∑ i : α, a i ≤ K := by
    have hreal : ((∑ i : α, a i : ℕ) : ℝ) ≤ (K : ℝ) := by
      calc
        ((∑ i : α, a i : ℕ) : ℝ) = ∑ i : α, (a i : ℝ) := Nat.cast_sum _ _
        _ ≤ ∑ i : α, (K : ℝ) * p i := Finset.sum_le_sum (fun i _ => ha_le i)
        _ = (K : ℝ) * ∑ i : α, p i := (Finset.mul_sum _ _ _).symm
        _ = (K : ℝ) := by rw [hp.2, mul_one]
    exact_mod_cast hreal
  have hsum_a_lt : K < (∑ i : α, a i) + Fintype.card α := by
    have hreal : (K : ℝ) < ((∑ i : α, a i + Fintype.card α : ℕ) : ℝ) := by
      calc
        (K : ℝ) = (K : ℝ) * ∑ i : α, p i := by rw [hp.2, mul_one]
        _ = ∑ i : α, (K : ℝ) * p i := Finset.mul_sum _ _ _
        _ < ∑ i : α, ((a i : ℝ) + 1) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ha_lt i)
        _ = (∑ i : α, (a i : ℝ)) + (Fintype.card α : ℝ) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = ((∑ i : α, a i + Fintype.card α : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sum]
    exact_mod_cast hreal
  let R : ℕ := K - ∑ i : α, a i
  have hR_le : R ≤ (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq hR_le
  let c_nat : α → ℕ := fun i => a i + if i ∈ T then 1 else 0
  have hc_sum : ∑ i : α, c_nat i = K := by
    dsimp [c_nat]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one, hT_card]
    omega
  have hc_le : ∀ i, c_nat i ≤ K := fun i => by
    rw [← hc_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  let d : OMA.S_mo_449250.countGrid α K :=
    ⟨fun i => ⟨c_nat i, Nat.lt_succ_of_le (hc_le i)⟩, hc_sum⟩
  refine ⟨d, ?_⟩
  have hterm : ∀ i : α, |p i - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) i| ≤ 1 / (K : ℝ) := by
    intro i
    have hnum : |(K : ℝ) * p i - (c_nat i : ℝ)| ≤ 1 := by
      rw [abs_le]
      dsimp [c_nat]
      split_ifs
      · push_cast
        constructor <;> linarith [ha_le i, ha_lt i]
      · push_cast
        constructor <;> linarith [ha_le i, ha_lt i]
    have h_eq : p i - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) i =
        ((K : ℝ) * p i - (c_nat i : ℝ)) / (K : ℝ) := by
      dsimp [OMA.S_mo_449250.gridLaw, d]
      field_simp [hK_pos.ne']
    rw [h_eq, abs_div, abs_of_pos hK_pos]
    exact div_le_div_of_nonneg_right hnum hK_pos.le
  calc
    ∑ i : α, |p i - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) i|
        ≤ ∑ _i : α, 1 / (K : ℝ) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Fintype.card α : ℝ) / (K : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end OMA.P_mo_449250

theorem OMA.solution : type_of% @OMA.S_mo_449250.main := by
  intro two n
  obtain ⟨pStar, hpStar, hpStar_max⟩ := OMA.P_mo_449250.exists_simplex_maximizer two n
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨pStar, hpStar, OMA.P_mo_449250.isProbabilityMeasure_roadLaw n hpStar,
      OMA.P_mo_449250.expectedScore_roadLaw two n hpStar, ?_⟩
    intro P hP
    calc
      OMA.S_mo_449250.expectedScore two n P
          ≤ OMA.S_mo_449250.objective two n (OMA.P_mo_449250.pushSimplex n P) :=
        OMA.P_mo_449250.expectedScore_le_objective_pushSimplex two n P
      _ ≤ OMA.S_mo_449250.objective two n pStar :=
        hpStar_max _ (OMA.P_mo_449250.simplex_pushSimplex n P)
      _ = OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n pStar) :=
        (OMA.P_mo_449250.expectedScore_roadLaw two n hpStar).symm
  · intro p hp
    constructor
    · intro hp_max P hP
      calc
        OMA.S_mo_449250.expectedScore two n P
            ≤ OMA.S_mo_449250.objective two n (OMA.P_mo_449250.pushSimplex n P) :=
          OMA.P_mo_449250.expectedScore_le_objective_pushSimplex two n P
        _ ≤ OMA.S_mo_449250.objective two n p :=
          hp_max _ (OMA.P_mo_449250.simplex_pushSimplex n P)
        _ = OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n p) :=
          (OMA.P_mo_449250.expectedScore_roadLaw two n hp).symm
    · intro hP_max q hq
      have := OMA.P_mo_449250.isProbabilityMeasure_roadLaw n hq
      have h := hP_max (OMA.S_mo_449250.roadLaw n q) inferInstance
      rwa [OMA.P_mo_449250.expectedScore_roadLaw two n hq,
        OMA.P_mo_449250.expectedScore_roadLaw two n hp] at h
  · intro K hK
    have : Nonempty (OMA.S_mo_449250.Level n) := ⟨⟨0, by positivity⟩⟩
    let : Fintype (OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K) :=
      Subtype.fintype (fun c : OMA.S_mo_449250.Level n → Fin (K + 1) => ∑ i, (c i).val = K)
    obtain ⟨d, hd_approx⟩ := OMA.P_mo_449250.exists_grid_approx K hK hpStar
    have hne : (Finset.univ : Finset (OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K)).Nonempty :=
      ⟨d, Finset.mem_univ d⟩
    obtain ⟨cStar, _, hcStar_max⟩ := Finset.exists_max_image Finset.univ
      (fun c : OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K =>
        OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (c.val i).val))) hne
    refine ⟨cStar, fun e => hcStar_max e (Finset.mem_univ e), ?_⟩
    intro P hP
    have hd_sim : OMA.S_mo_449250.simplex (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)) :=
      OMA.P_mo_449250.simplex_gridLaw hK d
    have h_sens := OMA.P_mo_449250.abs_iidYield_sub_le (2 * n)
      (f := OMA.S_mo_449250.discreteScore two n) (B := (2 : ℝ) ^ n)
      hpStar hd_sim (by positivity) (fun v => by
        have hb := OMA.P_mo_449250.discreteScore_bounds two n v
        rw [abs_of_nonneg hb.1]
        exact hb.2)
    have h_card : (Fintype.card (OMA.S_mo_449250.Level n) : ℝ) = (2 : ℝ) ^ n := by
      simp [OMA.S_mo_449250.Level]
    rw [h_card] at hd_approx
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have h_diff : OMA.S_mo_449250.objective two n pStar -
          OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)) ≤
        (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
      calc
        OMA.S_mo_449250.objective two n pStar -
            OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val))
            ≤ |OMA.S_mo_449250.objective two n pStar -
                OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val))| :=
          le_abs_self _
        _ ≤ ((2 * n : ℕ) : ℝ) * (2 : ℝ) ^ n *
              ∑ i : OMA.S_mo_449250.Level n, |pStar i - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) i| :=
          h_sens
        _ ≤ ((2 * n : ℕ) : ℝ) * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hd_approx (by positivity)
        _ = (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
          push_cast
          ring
    have h_dc : OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)) ≤
        OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (cStar.val i).val)) :=
      hcStar_max d (Finset.mem_univ d)
    have h_P : OMA.S_mo_449250.expectedScore two n P ≤ OMA.S_mo_449250.objective two n pStar :=
      (OMA.P_mo_449250.expectedScore_le_objective_pushSimplex two n P).trans
        (hpStar_max _ (OMA.P_mo_449250.simplex_pushSimplex n P))
    linarith
