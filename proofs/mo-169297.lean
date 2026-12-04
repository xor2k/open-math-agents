import OMAStatements.S_mo_169297
import Mathlib

open OMA.S_mo_169297
open Finset

namespace OMA.Mo169297

variable {n d k : ℕ}

lemma moves_ge (d k : ℕ) : (1 : ℝ) ≤ moves d k := by
  have h : 1 ≤ moves d k := by
    have hp : 0 < moves d k := by
      simp only [moves, Move, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      positivity
    omega
  exact_mod_cast h

lemma moves_pos (d k : ℕ) : (0 : ℝ) < moves d k :=
  lt_of_lt_of_le zero_lt_one (moves_ge d k)

lemma sum_const_moves (c : ℝ) :
    (∑ _ : Move d k, c) = (moves d k : ℝ) * c := by
  simp [moves, nsmul_eq_mul]

lemma tail_eq (t : ℕ) (x : Config n d k) : tail t x = survival t x := by
  classical
  induction t generalizing x with
  | zero =>
    simp [tail, pathSafe, survival, Finset.univ_unique]
  | succ t ih =>
    rw [tail, survival]
    by_cases h : adjacent x
    · simp [pathSafe, h]
    · rw [if_neg h]
      have hs : (∑ w : Fin (t + 1) → Move d k, pathSafe (t + 1) x w) =
          ∑ m : Move d k, ∑ w : Fin t → Move d k, pathSafe t (advance x m) w := by
        rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Move d k)).sum_comp]
        simp [Fintype.sum_prod_type, pathSafe, h]
      rw [hs, pow_succ, ← div_div, Finset.sum_div]
      change (∑ m : Move d k, tail t (advance x m)) / moves d k = _
      simp_rw [ih]

lemma surv_nonneg (t : ℕ) (x : Config n d k) : 0 ≤ survival t x := by
  induction t generalizing x with
  | zero => rw [survival]; split <;> norm_num
  | succ t ih =>
    rw [survival]
    split
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun m _ => ih _) (moves_pos d k).le

lemma surv_le_one (t : ℕ) (x : Config n d k) : survival t x ≤ 1 := by
  induction t generalizing x with
  | zero => rw [survival]; split <;> norm_num
  | succ t ih =>
    rw [survival]
    split
    · exact zero_le_one
    · apply (div_le_iff₀ (moves_pos d k)).2
      calc
        _ ≤ ∑ _ : Move d k, (1 : ℝ) := Finset.sum_le_sum fun m _ => ih (advance x m)
        _ = _ := by rw [sum_const_moves, mul_one, one_mul]

lemma surv_step (t : ℕ) (x : Config n d k) : survival (t + 1) x ≤ survival t x := by
  induction t generalizing x with
  | zero =>
    by_cases h : adjacent x
    · simp [survival, h]
    · simpa [survival, h] using surv_le_one 1 x
  | succ t ih =>
    rw [survival, survival]
    split
    · simp_all
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih _) (moves_pos d k).le

lemma surv_anti {s t : ℕ} (h : s ≤ t) (x : Config n d k) :
    survival t x ≤ survival s x :=
  antitone_nat_of_succ_le (f := fun i => survival i x) (fun i => surv_step i x) h

lemma deficit_step (t : ℕ) (x : Config n d k) (m : Move d k) :
    (1 - survival t (advance x m)) / moves d k ≤ 1 - survival (t + 1) x := by
  rw [survival]
  split
  · rw [sub_zero]
    apply (div_le_iff₀ (moves_pos d k)).2
    have := surv_nonneg t (advance x m)
    have := moves_ge d k
    linarith
  · apply (div_le_iff₀ (moves_pos d k)).2
    have hsum : (∑ i : Move d k, (1 - survival t (advance x i))) =
        (moves d k : ℝ) - ∑ i : Move d k, survival t (advance x i) := by
      rw [Finset.sum_sub_distrib, sum_const_moves, mul_one]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (moves_pos d k).ne', ← hsum]
    exact Finset.single_le_sum (fun i _ => sub_nonneg.mpr (surv_le_one t _)) (mem_univ m)

lemma surv_mul_bound (s t : ℕ) (q : ℝ)
    (hq : ∀ x : Config n d k, survival t x ≤ q) (x : Config n d k) :
    survival (s + t) x ≤ q * survival s x := by
  induction s generalizing x with
  | zero =>
    rw [Nat.zero_add, survival]
    by_cases h : adjacent x
    · cases t <;> simp [survival, h]
    · simpa [h] using hq x
  | succ s ih =>
    rw [Nat.succ_add, survival, survival]
    by_cases h : adjacent x
    · simp [h]
    · simp only [if_neg h]
      rw [← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih _) (moves_pos d k).le

def follow (x : Config n d k) : List (Move d k) → Config n d k
  | [] => x
  | m :: l => follow (advance x m) l

lemma follow_append (x : Config n d k) (l r : List (Move d k)) :
    follow x (l ++ r) = follow (follow x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons m l ih => exact ih (advance x m)

lemma walker_ne (k : ℕ) : (0 : Fin (k+2)) ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  change 0 = 1 % (k + 2) at hh
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  omega

lemma follow_repeat (x : Config n d k) (j : Fin (d+1)) (a : ℕ) :
    let z := follow x (List.replicate a ((0, j, true) : Move d k))
    z 0 j = x 0 j + (a : ZMod (n+2)) ∧
      (∀ h, h ≠ j → z 0 h = x 0 h) ∧ z 1 = x 1 := by
  induction a generalizing x with
  | zero => simp [follow]
  | succ a ih =>
    let m : Move d k := (0,j,true)
    have h := ih (advance x m)
    change follow (advance x m) (List.replicate a m) 0 j = _ ∧ _ ∧ _ at h
    change follow (advance x m) (List.replicate a m) 0 j = _ ∧ _ ∧ _
    have h0 : advance x m 0 j = x 0 j + 1 := by simp [m, advance, shift]
    have h1 : advance x m 1 = x 1 := by
      exact Function.update_of_ne (Ne.symm (walker_ne k)) _ _
    have ho (i : Fin (d+1)) (hi : i ≠ j) : advance x m 0 i = x 0 i := by
      simp [m, advance, shift, Function.update_of_ne hi]
    refine ⟨?_, fun i hi => (h.2.1 i hi).trans (ho i hi), h.2.2.trans h1⟩
    rw [h.1, h0, Nat.cast_succ]
    ring

lemma reach_site (s : Finset (Fin (d+1))) (x : Config n d k) (y : Site n d) :
    ∃ l : List (Move d k), l.length ≤ s.card * (n+2) ∧
      (∀ j ∈ s, follow x l 0 j = y j) ∧ follow x l 1 = x 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [follow]⟩
  | @insert j s hj ih =>
    obtain ⟨l, hl, hcoord, hwalker⟩ := ih
    let z := follow x l
    let delta := y j - z 0 j
    let a := delta.val
    let r := List.replicate a ((0,j,true) : Move d k)
    have ha : a < n+2 := ZMod.val_lt delta
    have hc : (a : ZMod (n+2)) = delta := ZMod.natCast_zmod_val delta
    have hr := follow_repeat z j a
    refine ⟨l ++ r, ?_, ?_, ?_⟩
    · simp only [List.length_append, r, List.length_replicate,
        Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      omega
    · intro i hi
      rw [follow_append]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · change follow z r 0 _ = _
        rw [hr.1, hc]
        dsimp [delta]
        ring
      · have hij : i ≠ j := fun e => hj (e ▸ hi)
        exact (hr.2.1 i hij).trans (hcoord i hi)
    · rw [follow_append]
      exact hr.2.2.trans hwalker

lemma reach_adjacent (x : Config n d k) :
    ∃ l : List (Move d k), l.length ≤ block n d ∧ adjacent (follow x l) := by
  obtain ⟨l, hl, hcoord, hwalker⟩ :=
    reach_site univ x (shift (x 1) 0 true)
  refine ⟨l, ?_, 0, 1, walker_ne k, 0, true, ?_⟩
  · simpa [block] using hl
  · rw [hwalker]
    exact funext fun j => hcoord j (mem_univ j)

lemma deficit_list (x : Config n d k) (l : List (Move d k))
    (h : adjacent (follow x l)) :
    (1 / (moves d k : ℝ)) ^ l.length ≤ 1 - survival l.length x := by
  induction l generalizing x with
  | nil => simp [follow] at h; simp [survival, h]
  | cons m l ih =>
    have hh := ih (advance x m) h
    rw [List.length_cons, pow_succ, mul_one_div]
    exact (div_le_div_of_nonneg_right hh (moves_pos d k).le).trans (deficit_step _ _ _)

lemma unit_pos : 0 < unitError n d k := by
  unfold unitError
  exact pow_pos (one_div_pos.mpr (moves_pos d k)) _

lemma surv_block (x : Config n d k) : survival (block n d) x ≤ 1 - unitError n d k := by
  obtain ⟨l, hl, ha⟩ := reach_adjacent x
  have hb : (1 / (moves d k : ℝ)) ≤ 1 :=
    (div_le_iff₀ (moves_pos d k)).2 (by simpa using moves_ge d k)
  have he : unitError n d k ≤ (1 / (moves d k : ℝ)) ^ l.length :=
    pow_le_pow_of_le_one (one_div_pos.mpr (moves_pos d k)).le hb hl
  linarith [deficit_list x l ha, surv_anti hl x]

lemma rate_nonneg : 0 ≤ 1 - unitError n d k :=
  (surv_nonneg (block n d) (fun _ _ => 0 : Config n d k)).trans (surv_block _)

lemma rate_lt_one : 1 - unitError n d k < 1 := by
  have := unit_pos (n := n) (d := d) (k := k)
  linarith

lemma surv_blocks (j : ℕ) (x : Config n d k) :
    survival (j * block n d) x ≤ (1 - unitError n d k)^j := by
  induction j with
  | zero => simpa using surv_le_one 0 x
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ, mul_comm ((1 - unitError n d k)^j)]
    exact (surv_mul_bound _ _ _ surv_block x).trans
      (mul_le_mul_of_nonneg_left ih rate_nonneg)

lemma block_pos : 0 < block n d := by
  unfold block
  positivity

lemma partial_mono {s t : ℕ} (h : s ≤ t) (x : Config n d k) :
    partialMean s x ≤ partialMean t x := by
  unfold partialMean
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun i _ _ => surv_nonneg i x)

lemma partial_blocks (j : ℕ) (x : Config n d k) :
    partialMean (j * block n d) x ≤
      (block n d : ℝ) * ∑ i ∈ range j, (1 - unitError n d k)^i := by
  induction j with
  | zero => simp [partialMean]
  | succ j ih =>
    have hsum : (∑ i ∈ range (block n d), survival (j * block n d + i) x) ≤
        (block n d : ℝ) * (1 - unitError n d k)^j := by
      calc
        _ ≤ ∑ _ ∈ range (block n d), (1 - unitError n d k)^j :=
          Finset.sum_le_sum fun i _ =>
            (surv_anti (Nat.le_add_right _ _) x).trans (surv_blocks j x)
        _ = _ := by simp [nsmul_eq_mul]
    rw [Nat.succ_mul, partialMean, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
    exact add_le_add ih hsum

lemma partial_uniform (m : ℕ) (x : Config n d k) :
    partialMean m x ≤ (block n d : ℝ) / unitError n d k := by
  have hm : m ≤ m * block n d := by
    simpa using Nat.mul_le_mul_left m (block_pos (n := n) (d := d))
  refine (partial_mono hm x).trans ((partial_blocks m x).trans ?_)
  have hr0 := rate_nonneg (n := n) (d := d) (k := k)
  have hr1 := rate_lt_one (n := n) (d := d) (k := k)
  have hg := summable_geometric_of_lt_one hr0 hr1
  have h := hg.sum_le_tsum (range m) (fun i _ => pow_nonneg hr0 i)
  rw [tsum_geometric_of_lt_one hr0 hr1, sub_sub_cancel] at h
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (block n d)) using 1
  simp [div_eq_mul_inv]

lemma surv_summable (x : Config n d k) : Summable (fun i => survival i x) := by
  exact summable_of_sum_range_le (fun i => surv_nonneg i x) (fun i => partial_uniform i x)

lemma partial_le_mean (m : ℕ) (x : Config n d k) : partialMean m x ≤ mean x := by
  simp only [mean, tail_eq]
  exact (surv_summable x).sum_le_tsum (range m) (fun i _ => surv_nonneg i x)

lemma mean_le_of_partial_le (x : Config n d k) (c : ℝ)
    (h : ∀ i, partialMean i x ≤ c) : mean x ≤ c := by
  simp only [mean, tail_eq]
  exact le_of_tendsto (surv_summable x).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall h)

lemma mean_add_bound (m : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ y : Config n d k, survival m y ≤ q) (x : Config n d k) :
    mean x ≤ partialMean m x + q * mean x := by
  apply mean_le_of_partial_le
  intro i
  refine (partial_mono (Nat.le_add_left i m) x).trans ?_
  have hsum : (∑ t ∈ range i, survival (m+t) x) ≤ q * partialMean i x := by
    rw [partialMean, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by
      rw [Nat.add_comm m t]
      exact surv_mul_bound t m q hq x
  rw [partialMean, Finset.sum_range_add]
  exact add_le_add le_rfl (hsum.trans (mul_le_mul_of_nonneg_left (partial_le_mean i x) hq0))

lemma le_worst (f : Config n d k → ℝ) (x : Config n d k) : f x ≤ worst f := by
  unfold worst
  exact Finset.le_sup' f (mem_univ x)

lemma worst_le (f : Config n d k → ℝ) (c : ℝ) (h : ∀ x, f x ≤ c) : worst f ≤ c := by
  unfold worst
  exact Finset.sup'_le _ _ (fun x _ => h x)

end OMA.Mo169297

open OMA.Mo169297

theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  refine ⟨tail_eq, ?_, ?_⟩
  · intro j x
    refine ⟨partial_le_mean _ x, ?_⟩
    have hr : 0 ≤ (1 - unitError n d k)^j := pow_nonneg rate_nonneg _
    have hc := mean_le_of_partial_le x _ (fun i => partial_uniform i x)
    exact (mean_add_bound _ _ hr (surv_blocks j) x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hr))
  · intro m hm
    let q := worst (@survival n d k m)
    let a := worst (@partialMean n d k m)
    change q < 1 ∧ a ≤ worst (@mean n d k) ∧ worst (@mean n d k) ≤ a / (1 - q)
    have hq : q < 1 :=
      (worst_le _ _ fun x => (surv_anti hm x).trans (surv_block x)).trans_lt rate_lt_one
    have hq0 : 0 ≤ q := by
      let x : Config n d k := fun _ _ => 0
      exact (surv_nonneg m x).trans (le_worst _ x)
    refine ⟨hq, worst_le _ _ (fun x => (partial_le_mean m x).trans (le_worst _ x)), ?_⟩
    apply worst_le
    intro x
    have h := mean_add_bound m q hq0 (fun y => le_worst _ y) x
    have ha : partialMean m x ≤ a := le_worst _ x
    apply (le_div_iff₀ (sub_pos.mpr hq)).2
    linarith
