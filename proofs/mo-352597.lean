import OMAStatements.S_mo_352597

open OMA.S_mo_352597
open MeasureTheory Set
open scoped ENNReal BigOperators

lemma walk_sign_neg (z : ℝ) : signAt z = 0 ↔ z < 0 := by
  by_cases hn : z < 0
  · simp [signAt, hn]
  · by_cases hp : 0 < z <;> simp [signAt, hn, hp]

lemma walk_sign_pos (z : ℝ) : signAt z = 2 ↔ 0 < z := by
  by_cases hn : z < 0
  · simp [signAt, hn, not_lt_of_ge hn.le]
  · by_cases hp : 0 < z <;> simp [signAt, hn, hp]

lemma walk_sign_middle (z : ℝ) :
    signAt z = 1 ↔ ¬ z < 0 ∧ ¬ 0 < z := by
  by_cases hn : z < 0
  · simp [signAt, hn]
  · by_cases hp : 0 < z <;> simp [signAt, hn, hp]

lemma walk_value_measurable {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun x : Fin n → ℝ => walkValue x j) := by
  unfold walkValue
  apply Finset.measurable_sum
  intro i hi
  by_cases h : i.val < j.val
  · simpa only [if_pos h] using (measurable_pi_apply i :
      Measurable (fun x : Fin n → ℝ => x i))
  · simpa only [if_neg h] using (measurable_const :
      Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))

lemma walk_region_measurable {n : ℕ} (s : Fin (n + 1) → Fin 3) :
    MeasurableSet (region s) := by
  rw [show region s = ⋂ j, {x | signAt (walkValue x j) = s j} by
    ext x
    simp [region]]
  apply MeasurableSet.iInter
  intro j
  have hn : MeasurableSet {x : Fin n → ℝ | walkValue x j < 0} :=
    measurableSet_lt (walk_value_measurable j) measurable_const
  have hp : MeasurableSet {x : Fin n → ℝ | 0 < walkValue x j} :=
    measurableSet_lt measurable_const (walk_value_measurable j)
  generalize s j = c
  fin_cases c
  · change MeasurableSet {x | signAt (walkValue x j) = 0}
    simpa only [walk_sign_neg] using hn
  · change MeasurableSet {x | signAt (walkValue x j) = 1}
    simp only [walk_sign_middle]
    exact hn.compl.inter hp.compl
  · change MeasurableSet {x | signAt (walkValue x j) = 2}
    simpa only [walk_sign_pos] using hp

theorem OMA.solution : type_of% @OMA.S_mo_352597.main := by
  classical
  intro n m
  let good : Finset (Fin (n + 1) → Fin 3) :=
    Finset.univ.filter (fun s => ¬ hasCrossings m s)
  have hevent : noCrossings (n := n) m = ⋃ s ∈ good, region s := by
    ext x
    have hc : x ∈ noCrossings m ↔ ¬ hasCrossings m (fun j => signAt (walkValue x j)) := by
      simp only [noCrossings, mem_ofPred_eq, hasCrossings, walk_sign_neg, walk_sign_pos]
    rw [hc]
    simp only [mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨_, h, fun _ => rfl⟩
    · rintro ⟨s, hs, hx⟩
      have he : (fun j => signAt (walkValue x j)) = s := funext hx
      rwa [he]
  have hdis : (↑good : Set (Fin (n + 1) → Fin 3)).PairwiseDisjoint region := by
    intro s hs t ht hst
    apply Set.disjoint_left.mpr
    intro x hxs hxt
    exact hst (funext fun j => (hxs j).symm.trans (hxt j))
  rw [hevent, measure_biUnion_finset hdis]
  · rfl
  · intro s hs
    exact walk_region_measurable s
