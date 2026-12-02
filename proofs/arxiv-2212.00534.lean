import OMAStatements.S_arxiv_2212_00534

namespace OMA.CrossingBridge

open S_arxiv_2212_00534
open Finset

noncomputable section

private def count {m : ℕ} (p : (Fin m → Bool) → Prop) : ℕ := by
  classical
  exact (univ.filter p).card

private theorem count_filter {m : ℕ} (p : (Fin m → Bool) → Prop) [DecidablePred p] :
    count p = (univ.filter p).card := by
  unfold count
  rw [filter_congr_decidable]

private theorem count_congr {m : ℕ} {p q : (Fin m → Bool) → Prop}
    (h : ∀ s, p s ↔ q s) : count p = count q := by
  rw [show p = q from funext (fun s => propext (h s))]

private theorem count_zero (p : (Fin 0 → Bool) → Prop) (q : Prop) [Decidable q]
    (h : ∀ s, p s ↔ q) : count p = if q then 1 else 0 := by
  classical
  rw [count_congr (q := fun _ => q) h]
  by_cases hq : q <;> simp [count, hq]

private theorem count_cons {m : ℕ} (p : (Fin (m + 1) → Bool) → Prop) :
    count p = count (fun s => p (Fin.cons true s)) + count (fun s => p (Fin.cons false s)) := by
  classical
  simp only [count, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

private def step (b : Bool) : ℤ := if b then 1 else -1

private def edge (x y : ℤ) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

private instance (x y : ℤ) : Decidable (edge x y) := by
  unfold edge
  infer_instance

private def edgeCount (x y : ℤ) : ℕ := if edge x y then 1 else 0

private def fromCrossings {m : ℕ} (x : ℤ) (s : Fin m → Bool) : ℕ :=
  ∑ t ∈ range m, edgeCount (x + walkPos s t) (x + walkPos s (t + 1))

private theorem fromCrossings_zero {m : ℕ} (s : Fin m → Bool) :
    fromCrossings 0 s = crossings s := by
  simp [fromCrossings, crossings, edgeCount, edge]

private theorem pos_zero {m : ℕ} (s : Fin m → Bool) : walkPos s 0 = 0 := by
  simp [walkPos]

private theorem pos_cons {m : ℕ} (b : Bool) (s : Fin m → Bool) (t : ℕ) :
    walkPos (Fin.cons b s) (t + 1) = step b + walkPos s t := by
  rw [walkPos, Fin.sum_univ_succ, walkPos]
  simp [step]

private theorem cross_cons {m : ℕ} (x : ℤ) (b : Bool) (s : Fin m → Bool) :
    fromCrossings x (Fin.cons b s) =
      fromCrossings (x + step b) s + edgeCount x (x + step b) := by
  simp [fromCrossings, sum_range_succ', pos_cons, pos_zero, add_assoc]

private def bridgeCount (m : ℕ) (x : ℤ) (r : ℕ) : ℕ :=
  count (fun s : Fin m → Bool => x + walkPos s m = 0 ∧ r ≤ fromCrossings x s)

private def endpointCount (m : ℕ) (d : ℤ) : ℕ :=
  count (fun s : Fin m → Bool => walkPos s m = d)

private theorem bridge_succ (m : ℕ) (x : ℤ) (r : ℕ) :
    bridgeCount (m + 1) x r =
      bridgeCount m (x + 1) (r - edgeCount x (x + 1)) +
      bridgeCount m (x - 1) (r - edgeCount x (x - 1)) := by
  rw [bridgeCount, count_cons, bridgeCount, bridgeCount]
  congr 1 <;> apply count_congr <;> intro s <;>
    simp [pos_cons, cross_cons, step, sub_eq_add_neg, ← add_assoc]

private theorem endpoint_succ (m : ℕ) (d : ℤ) :
    endpointCount (m + 1) d = endpointCount m (d - 1) + endpointCount m (d + 1) := by
  rw [endpointCount, count_cons, endpointCount, endpointCount]
  congr 1 <;> apply count_congr <;> intro s <;> rw [pos_cons] <;> simp [step] <;> omega

/-- The remaining number of crossings has the parity required to end on the nonpositive side. -/
private def valid (x : ℤ) (r : ℕ) : Prop :=
  r = 0 ∨ r % 2 = if x ≤ 0 then 0 else 1

/-- Before the required crossings, the displacement is the distance to the next crossing
plus the displacement for the subsequent crossings. Afterward it is the displacement to zero. -/
private def displacement (x : ℤ) (r : ℕ) : ℤ :=
  if r = 0 then -x else if x ≤ 0 then (r : ℤ) - x else (r : ℤ) + x - 1

private theorem state_step (x : ℤ) (r : ℕ) (b : Bool) (h : valid x r) :
    let y := x + step b
    let r' := r - edgeCount x y
    valid y r' ∧
      displacement y r' =
        displacement x r - (if r = 0 ∨ x ≤ 0 then step b else -step b) := by
  dsimp only
  set y := x + step b with hy
  have hb : step b = 1 ∨ step b = -1 := by
    cases b <;> simp [step]
  have he : edge x y ↔ (x ≤ 0 ∧ ¬y ≤ 0) ∨ (¬x ≤ 0 ∧ y ≤ 0) := by
    unfold edge
    rcases hb with hb | hb <;> omega
  by_cases hx : x ≤ 0 <;> by_cases hy₀ : y ≤ 0 <;>
    simp [edgeCount, he, hx, hy₀, valid, displacement] at h ⊢ <;>
    (try split_ifs) <;> rcases hb with hb | hb <;> omega

private theorem bridge_eq_endpoint (m : ℕ) (x : ℤ) (r : ℕ) (h : valid x r) :
    bridgeCount m x r = endpointCount m (displacement x r) := by
  induction m generalizing x r with
  | zero =>
      have hd : (x = 0 ∧ r = 0) ↔ 0 = displacement x r := by
        unfold displacement
        split_ifs <;> omega
      rw [bridgeCount, endpointCount,
        count_zero _ (x = 0 ∧ r = 0) (by intro s; simp [pos_zero, fromCrossings]),
        count_zero _ (0 = displacement x r) (by intro s; simp [pos_zero])]
      simp [hd]
  | succ m ih =>
      have hp := state_step x r true h
      have hm := state_step x r false h
      simp only [step, Bool.false_eq_true, if_false, if_true, ← sub_eq_add_neg] at hp hm
      rw [bridge_succ, endpoint_succ, ih _ _ hp.1, ih _ _ hm.1, hp.2, hm.2]
      by_cases hor : r = 0 ∨ x ≤ 0
      · simp [hor, sub_neg_eq_add]
      · simp [hor, sub_neg_eq_add, add_comm]

private def upCount {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∑ i, if s i then 1 else 0

private theorem up_cons {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    upCount (Fin.cons b s) = (if b then 1 else 0) + upCount s := by
  rw [upCount, Fin.sum_univ_succ, upCount]
  simp

private theorem count_up (m j : ℕ) :
    count (fun s : Fin m → Bool => upCount s = j) = m.choose j := by
  induction m generalizing j with
  | zero =>
      rw [count_zero _ (0 = j)]
      · cases j <;> simp
      · intro s
        simp [upCount]
  | succ m ih =>
      rw [count_cons]
      cases j with
      | zero =>
          rw [count_congr (p := fun s => upCount (Fin.cons true s) = 0)
                (q := fun _ => False) (by intro s; simp [up_cons]),
            count_congr (p := fun s => upCount (Fin.cons false s) = 0)
                (q := fun s => upCount s = 0) (by intro s; simp [up_cons]), ih]
          simp [count]
      | succ j =>
          rw [count_congr (p := fun s => upCount (Fin.cons true s) = j + 1)
                (q := fun s => upCount s = j) (by intro s; simp [up_cons]; omega),
            count_congr (p := fun s => upCount (Fin.cons false s) = j + 1)
                (q := fun s => upCount s = j + 1) (by intro s; simp [up_cons]),
            ih, ih, Nat.choose_succ_succ]

private theorem pos_end {m : ℕ} (s : Fin m → Bool) :
    walkPos s m = 2 * (upCount s : ℤ) - m := by
  induction m with
  | zero => simp [pos_zero, upCount]
  | succ m ih =>
      rcases Fin.exists_cons s with ⟨b, s, rfl⟩
      rw [pos_cons, ih s, up_cons]
      cases b <;> simp [step] <;> omega

private theorem endpoint_even (n k : ℕ) :
    endpointCount (2 * n) (2 * (k : ℤ)) = (2 * n).choose (n + k) := by
  rw [endpointCount, ← count_up]
  apply count_congr
  intro s
  rw [pos_end]
  push_cast
  omega

private theorem cond_exact (n k : ℕ) :
    condProb n k = ((2 * n).choose (n + k) : ℚ) / ((2 * n).choose n : ℚ) := by
  have num : count (fun s : Fin (2 * n) → Bool =>
      walkPos s (2 * n) = 0 ∧ 2 * k ≤ crossings s) = (2 * n).choose (n + k) := by
    have h := bridge_eq_endpoint (2 * n) 0 (2 * k) (by simp [valid])
    have hd : displacement 0 (2 * k) = 2 * (k : ℤ) := by
      by_cases hk : k = 0 <;> simp [displacement, hk]
    rw [hd, endpoint_even] at h
    simpa [bridgeCount, fromCrossings_zero] using h
  have den : count (fun s : Fin (2 * n) → Bool => walkPos s (2 * n) = 0) =
      (2 * n).choose n := by
    simpa [endpointCount] using endpoint_even n 0
  rw [count_filter] at num den
  rw [condProb, num, den]

private theorem choose_index_mono {m i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ m) :
    m.choose i ≤ m.choose j := by
  induction hij using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih =>
      exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

private theorem choose_expand_upper (m j a : ℕ) (h : 2 * j ≤ m) :
    (m + a).choose j ≤ 2 ^ a * m.choose j := by
  induction a with
  | zero => simp
  | succ a ih =>
      cases j with
      | zero =>
          simp only [Nat.choose_zero_right, mul_one]
          exact Nat.succ_le_of_lt (by positivity)
      | succ j =>
          rw [← Nat.add_assoc, Nat.choose_succ_succ', pow_succ]
          have hc : (m + a).choose j ≤ (m + a).choose (j + 1) :=
            choose_index_mono (by omega) (by omega)
          calc
            _ ≤ 2 * (m + a).choose (j + 1) := by omega
            _ ≤ 2 * (2 ^ a * m.choose (j + 1)) := Nat.mul_le_mul_left _ ih
            _ = _ := by ring

/-- At least half the subsets of a set of size `2 * k` have size at most `k`. -/
private theorem half_choose (k : ℕ) (hk : 0 < k) :
    2 ^ (2 * k - 1) ≤ ∑ i ∈ range (k + 1), (2 * k).choose i := by
  have hreflect :
      (∑ i ∈ Ico (k + 1) (2 * k + 1), (2 * k).choose i) =
        ∑ i ∈ range k, (2 * k).choose i := by
    calc
      _ = ∑ i ∈ Ico 0 k, (2 * k).choose (2 * k - i) := by
        symm
        simpa only [show 2 * k + 1 - k = k + 1 by omega, Nat.sub_zero] using
          (sum_Ico_reflect (fun i => (2 * k).choose i) 0 (m := k) (n := 2 * k) (by omega))
      _ = _ := by
        rw [range_eq_Ico]
        apply sum_congr rfl
        intro i hi
        rw [mem_Ico] at hi
        exact Nat.choose_symm (by omega)
  have hsubset :
      (∑ i ∈ range k, (2 * k).choose i) ≤ ∑ i ∈ range (k + 1), (2 * k).choose i :=
    sum_le_sum_of_subset (range_mono (by omega))
  have hsum : (∑ i ∈ range (k + 1), (2 * k).choose i) +
      (∑ i ∈ Ico (k + 1) (2 * k + 1), (2 * k).choose i) = 2 ^ (2 * k) := by
    rw [sum_range_add_sum_Ico _ (by omega), Nat.sum_range_choose]
  have hpow : 2 ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
    rw [pow_succ]
  rw [hreflect, hpow] at hsum
  omega

private theorem choose_expand_lower (j k : ℕ) (hk : 0 < k) (hkj : k ≤ j) :
    2 ^ (2 * k - 1) * (2 * j).choose (j - k) ≤ (2 * k + 2 * j).choose j := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ (∑ i ∈ range (k + 1), (2 * k).choose i) * (2 * j).choose (j - k) :=
      Nat.mul_le_mul_right _ (half_choose k hk)
    _ = ∑ i ∈ range (k + 1), (2 * k).choose i * (2 * j).choose (j - k) :=
      sum_mul ..
    _ ≤ ∑ i ∈ range (k + 1), (2 * k).choose i * (2 * j).choose (j - i) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact Nat.mul_le_mul_left _ (choose_index_mono (by omega) (by omega))
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

private theorem lower_count (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    2 ^ (2 * k - 1) * (2 * n - 2 * k).choose n ≤ (2 * n).choose (n + k) := by
  by_cases h : 2 * k ≤ n
  · have hs : (2 * n).choose (n - k) = (2 * n).choose (n + k) := by
      simpa only [show 2 * n - (n + k) = n - k by omega] using
        Nat.choose_symm (n := 2 * n) (k := n + k) (by omega)
    rw [← hs, ← Nat.choose_symm (n := 2 * n - 2 * k) (k := n) (by omega)]
    have hc := choose_expand_lower (n - k) k hk (by omega)
    rw [show 2 * k + 2 * (n - k) = 2 * n by omega,
      show 2 * (n - k) = 2 * n - 2 * k by omega,
      show n - k - k = 2 * n - 2 * k - n by omega] at hc
    exact hc
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n - 2 * k < n), mul_zero]
    exact Nat.zero_le _

private theorem upper_count (n k : ℕ) :
    (2 * n).choose (n + k) ≤ 2 ^ k * (2 * n - k).choose n := by
  by_cases h : k ≤ n
  · have h₁ := Nat.choose_symm (n := 2 * n) (k := n + k) (by omega)
    have h₂ := Nat.choose_symm (n := 2 * n - k) (k := n) (by omega)
    rw [show 2 * n - (n + k) = n - k by omega] at h₁
    rw [show 2 * n - k - n = n - k by omega] at h₂
    rw [← h₁, ← h₂]
    simpa only [show (2 * n - k) + k = 2 * n by omega] using
      choose_expand_upper (2 * n - k) (n - k) k (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n < n + k)]
    exact Nat.zero_le _

end

end OMA.CrossingBridge

open OMA.CrossingBridge in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := by
  intro n k hn hk
  rw [cond_exact]
  have hden : 0 < ((2 * n).choose n : ℚ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
  constructor
  · apply (div_le_div_iff_of_pos_right hden).2
    exact_mod_cast lower_count n k hn hk
  · apply (div_le_div_iff_of_pos_right hden).2
    exact_mod_cast upper_count n k

