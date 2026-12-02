import OMAStatements.S_mo_453855
import Mathlib

open OMA.S_mo_453855
open scoped BigOperators ENNReal

namespace OMA

private def examsLeft {n : ℕ} (state : State n) : ℕ :=
  ∑ i, (n - (state i).val)

private theorem examsLeft_le {n : ℕ} (state : State n) : examsLeft state ≤ n * n := by
  calc
    examsLeft state ≤ ∑ _ : Fin n, n :=
      Finset.sum_le_sum fun _ _ => Nat.sub_le ..
    _ = n * n := by simp

private theorem examsLeft_pos {n : ℕ} {state : State n} (h : ¬ complete state) :
    0 < examsLeft state := by
  simp only [complete, not_forall] at h
  obtain ⟨i, hi⟩ := h
  have hlt : (state i).val < n := by have := (state i).isLt; omega
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt hlt)
    (Finset.single_le_sum (f := fun i => n - (state i).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem examsLeft_advance_lt {n : ℕ} {state : State n} {outcome : Outcomes n}
    (h : outcome ∈ progressed state) : examsLeft (advance state outcome) < examsLeft state := by
  have changed : advance state outcome ≠ state := (Finset.mem_filter.mp h).2
  have steps (i : Fin n) :
      (advance state outcome i).val = (state i).val ∨
        (advance state outcome i).val = (state i).val + 1 := by
    unfold advance
    split <;> simp
  refine Finset.sum_lt_sum (fun i _ => ?_) ?_
  · rcases steps i with hi | hi <;> omega
  · obtain ⟨i, hi⟩ : ∃ i, advance state outcome i ≠ state i := by
      by_contra! hEq
      exact changed (funext hEq)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rcases steps i with hval | hval
    · exact (hi (Fin.ext hval)).elim
    · have hbound := (advance state outcome i).isLt
      omega

private theorem progressed_pos {n : ℕ} {state : State n} (h : ¬ complete state) :
    0 < (progressed state).card := by
  let unfinished := Finset.univ.filter fun i : Fin n => (state i).val < n
  have hne : unfinished.Nonempty := by
    simp only [complete, not_forall] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    have := (state i).isLt
    omega
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image unfinished Fin.val hne
  have hi' : (state i).val < n := (Finset.mem_filter.mp hi).2
  have hattempt : canAttempt state i := by
    refine ⟨hi', ?_⟩
    by_cases hzero : i.val = 0
    · exact Or.inl hzero
    · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hjdone : (state j).val = n := by
        by_contra hjne
        have hjlt : (state j).val < n := by have := (state j).isLt; omega
        have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩)
        omega
      refine Or.inr ⟨j, hj, Fin.lt_def.mpr ?_⟩
      rw [hjdone]
      exact hi'
  refine Finset.card_pos.mpr ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro heq
  have hval := congrArg (fun s : State n => (s i).val) heq
  change (advance state (fun _ => true) i).val = (state i).val at hval
  rw [advance, dif_pos ⟨hattempt, rfl⟩] at hval
  change (state i).val + 1 = (state i).val at hval
  omega

private theorem advance_complete {n : ℕ} {state : State n} (h : complete state)
    (outcome : Outcomes n) : advance state outcome = state := by
  funext i
  have hnot : ¬ canAttempt state i := fun hi => (Nat.ne_of_lt hi.1) (h i)
  simp [advance, hnot]

private theorem fold_complete {n : ℕ} {state : State n} (h : complete state)
    (outcomes : List (Outcomes n)) : outcomes.foldl advance state = state := by
  induction outcomes with
  | nil => rfl
  | cons a l ih => simpa only [List.foldl_cons, advance_complete h a] using ih

private noncomputable def tail {n : ℕ} (state : State n) (t : ℕ) : ℝ≥0∞ :=
  ((Finset.univ.filter fun outcomes : Fin t → Outcomes n =>
    ¬ complete ((List.ofFn outcomes).foldl advance state)).card : ℝ≥0∞) /
      ((2 : ℝ≥0∞) ^ n) ^ t

private theorem tail_complete {n t : ℕ} {state : State n} (h : complete state) :
    tail state t = 0 := by
  simp [tail, fold_complete h, h]

private theorem tail_zero {n : ℕ} {state : State n} (h : ¬ complete state) :
    tail state 0 = 1 := by
  simp [tail, h]

private theorem tail_succ {n : ℕ} (state : State n) (t : ℕ) :
    tail state (t + 1) = (∑ outcome, tail (advance state outcome) t) / (2 : ℝ≥0∞) ^ n := by
  simp only [tail, ← Finset.sum_boole, div_eq_mul_inv, ← Finset.sum_mul, pow_succ, mul_assoc]
  rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by finiteness))]
  congr 1
  let e := Fin.consEquiv (fun _ : Fin (t + 1) => Outcomes n)
  rw [← Fintype.sum_equiv e (fun x : Outcomes n × (Fin t → Outcomes n) =>
    if ¬ complete ((List.ofFn x.2).foldl advance (advance state x.1)) then 1 else 0) _]
  · rw [Fintype.sum_prod_type]
  · intro x
    simp [e, Fin.consEquiv_apply, List.ofFn_succ]

private noncomputable def prefixSum {n : ℕ} (state : State n) (k : ℕ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range k, tail state t

private noncomputable def total {n : ℕ} (state : State n) : ℝ≥0∞ :=
  ∑' t, tail state t

private theorem prefixSum_succ {n : ℕ} {state : State n} (h : ¬ complete state) (k : ℕ) :
    prefixSum state (k + 1) =
      1 + (∑ outcome, prefixSum (advance state outcome) k) / (2 : ℝ≥0∞) ^ n := by
  unfold prefixSum
  rw [Finset.sum_range_succ', tail_zero h, add_comm]
  simp only [tail_succ, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem total_eq {n : ℕ} {state : State n} (h : ¬ complete state) :
    total state = 1 + (∑ outcome, total (advance state outcome)) / (2 : ℝ≥0∞) ^ n := by
  unfold total
  rw [tsum_eq_zero_add' ENNReal.summable, tail_zero h]
  simp only [tail_succ, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

private theorem sum_successors {n : ℕ} (state : State n) (f : State n → ℝ≥0∞) :
    (∑ outcome, f (advance state outcome)) =
      (∑ outcome ∈ progressed state, f (advance state outcome)) +
        ((progressed state)ᶜ.card : ℝ≥0∞) * f state := by
  rw [← Finset.sum_add_sum_compl (progressed state)]
  congr 1
  calc
    ∑ outcome ∈ (progressed state)ᶜ, f (advance state outcome) =
        ∑ _outcome ∈ (progressed state)ᶜ, f state := by
      apply Finset.sum_congr rfl
      intro outcome h
      have heq : advance state outcome = state := by
        simpa [progressed] using h
      rw [heq]
    _ = _ := by simp [nsmul_eq_mul]

private theorem holding_equation {d p h x s : ℝ≥0∞} (hcard : p + h = d)
    (hd₀ : d ≠ 0) (hdTop : d ≠ ∞) :
    x = 1 + (s + h * x) / d ↔ p * x + h * x = (d + s) + h * x := by
  calc
    _ ↔ x = (d + (s + h * x)) / d := by
      rw [ENNReal.add_div (a := d), ENNReal.div_self hd₀ hdTop]
    _ ↔ d * x = d + (s + h * x) := ENNReal.eq_div_iff hd₀ hdTop
    _ ↔ _ := by
      rw [show d * x = p * x + h * x by rw [← hcard, add_mul], add_assoc]

private theorem total_eq_remainingTime {n : ℕ} (fuel : ℕ) (state : State n)
    (hle : examsLeft state ≤ fuel) :
    total state ≠ ∞ ∧ (total state).toReal = (remainingTime fuel state : ℝ) := by
  induction fuel generalizing state with
  | zero =>
    have hdone : complete state := by
      by_contra hn
      exact (Nat.not_lt_of_ge hle) (examsLeft_pos hn)
    simp [total, tail_complete hdone, remainingTime]
  | succ fuel ih =>
    by_cases hdone : complete state
    · rw [remainingTime, if_pos hdone]
      simp [total, tail_complete hdone]
    have hnext (outcome : Outcomes n) (ho : outcome ∈ progressed state) :
        total (advance state outcome) ≠ ∞ ∧
          (total (advance state outcome)).toReal =
            (remainingTime fuel (advance state outcome) : ℝ) :=
      ih (advance state outcome) (by have := examsLeft_advance_lt ho; omega)
    let d : ℝ≥0∞ := (2 : ℝ≥0∞) ^ n
    let p : ℝ≥0∞ := (progressed state).card
    let h : ℝ≥0∞ := (progressed state)ᶜ.card
    let s : ℝ≥0∞ := ∑ outcome ∈ progressed state, total (advance state outcome)
    have hcard : p + h = d := by
      simp [p, h, d, ← Nat.cast_add, Finset.card_add_card_compl]
    have hd₀ : d ≠ 0 := by simp [d]
    have hdTop : d ≠ ∞ := by dsimp [d]; finiteness
    have hp₀ : p ≠ 0 := by
      dsimp [p]
      exact_mod_cast (Nat.ne_of_gt (progressed_pos hdone))
    have hpTop : p ≠ ∞ := ENNReal.natCast_ne_top _
    have hsTop : s ≠ ∞ := ENNReal.sum_ne_top.mpr fun outcome ho => (hnext outcome ho).1
    let bound := (d + s) / p
    have hbound : bound = 1 + (s + h * bound) / d := by
      apply (holding_equation hcard hd₀ hdTop).mpr
      rw [show p * bound = d + s from ENNReal.mul_div_cancel hp₀ hpTop]
    -- The solution of the one-step equation bounds every finite tail sum.
    have hprefix (k : ℕ) : prefixSum state k ≤ bound := by
      induction k with
      | zero => simp [prefixSum]
      | succ k ihk =>
        rw [prefixSum_succ hdone, sum_successors state (fun s => prefixSum s k)]
        calc
          _ ≤ 1 + (s + h * bound) / d := by
            gcongr
            exact Finset.sum_le_sum fun _ _ => ENNReal.sum_le_tsum _
          _ = bound := hbound.symm
    have hfinite : total state ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hdTop, hsTop⟩) hp₀)
        (ENNReal.tsum_le_of_sum_range_le hprefix)
    have hvalue : total state = bound := by
      have heq : total state = 1 + (s + h * total state) / d := by
        simpa only [sum_successors] using total_eq hdone
      have hmul := (holding_equation hcard hd₀ hdTop).mp heq
      exact (ENNReal.eq_div_iff hp₀ hpTop).mpr
        ((ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfinite)).mp hmul)
    refine ⟨hfinite, ?_⟩
    rw [hvalue, show bound = (d + s) / p from rfl, ENNReal.toReal_div,
      ENNReal.toReal_add hdTop hsTop, remainingTime, if_neg hdone]
    have hsum : s.toReal =
        ∑ outcome ∈ progressed state, (remainingTime fuel (advance state outcome) : ℝ) := by
      rw [show s = ∑ outcome ∈ progressed state, total (advance state outcome) from rfl,
        ENNReal.toReal_sum (fun outcome ho => (hnext outcome ho).1)]
      exact Finset.sum_congr rfl fun outcome ho => (hnext outcome ho).2
    rw [hsum]
    simp [d, p, ENNReal.toReal_pow, ENNReal.toReal_natCast]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  have h := OMA.total_eq_remainingTime (n * n) (initial n) (OMA.examsLeft_le (initial n))
  rw [← h.2, ENNReal.ofReal_toReal h.1]
  unfold expectedSteps OMA.total
  congr with t
  unfold survival OMA.tail
  rw [pow_mul]
  congr 3
