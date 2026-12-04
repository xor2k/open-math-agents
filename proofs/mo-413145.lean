import OMAStatements.S_mo_413145
open OMA.S_mo_413145

open scoped BigOperators

namespace OMA.Mo413145

private lemma average_bounds (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ)
    (f : Finset ℕ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    0 ≤ average d n f ∧ average d n f ≤ 1 := by
  induction n generalizing f with
  | zero => exact hf ∅
  | succ n ih =>
    rw [average]
    obtain ⟨hl, hu⟩ := ih f hf
    obtain ⟨h'l, h'u⟩ := ih (fun s => f (insert n s)) (fun s => hf _)
    have hq : 0 ≤ 1 - d := sub_nonneg.mpr hd'
    constructor
    · exact add_nonneg (mul_nonneg hq hl) (mul_nonneg hd h'l)
    · calc
        _ ≤ (1 - d) * 1 + d * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu hq) (mul_le_mul_of_nonneg_left h'u hd)
        _ = 1 := by ring

private lemma average_change (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ)
    (f : Finset ℕ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    |average d n f - f ∅| ≤ (n : ℝ) * d := by
  induction n generalizing f with
  | zero => simp [average]
  | succ n ih =>
    have hq : 0 ≤ 1 - d := sub_nonneg.mpr hd'
    have hnd : 0 ≤ (n : ℝ) * d := by positivity
    have hg := average_bounds d hd hd' n (fun s => f (insert n s)) (fun s => hf _)
    have he := hf ∅
    have hdiff : |average d n (fun s => f (insert n s)) - f ∅| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hg.1, he.2], by linarith [hg.2, he.1]⟩
    rw [average]
    calc
      _ = |(1 - d) * (average d n f - f ∅) +
          d * (average d n (fun s => f (insert n s)) - f ∅)| := by
            congr 1
            ring
      _ ≤ |(1 - d) * (average d n f - f ∅)| +
          |d * (average d n (fun s => f (insert n s)) - f ∅)| := abs_add_le _ _
      _ ≤ (1 - d) * ((n : ℝ) * d) + d * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hd]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih f hf) hq)
          (mul_le_mul_of_nonneg_left hdiff hd)
      _ ≤ (↑(n + 1) : ℝ) * d := by
        push_cast
        nlinarith [mul_nonneg hd hnd]

private lemma average_first_order (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ)
    (f : Finset ℕ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (h0 : f ∅ = 0) :
    |average d n f - d * ∑ j ∈ Finset.range n, f {j}| ≤ (n : ℝ)^2 * d^2 := by
  induction n with
  | zero => simp [average, h0]
  | succ n ih =>
    have hA := average_change d hd hd' n f hf
    rw [h0, sub_zero] at hA
    have hB := average_change d hd hd' n (fun s => f (insert n s)) (fun s => hf _)
    change |average d n (fun s => f (insert n s)) - f {n}| ≤ (n : ℝ) * d at hB
    rw [average, Finset.sum_range_succ]
    calc
      _ = |(average d n f - d * ∑ j ∈ Finset.range n, f {j}) +
          d * (average d n (fun s => f (insert n s)) - f {n}) - d * average d n f| := by
            congr 1
            ring
      _ ≤ (|(average d n f - d * ∑ j ∈ Finset.range n, f {j})| +
          |d * (average d n (fun s => f (insert n s)) - f {n})|) +
          |d * average d n f| := by
            refine le_trans (abs_sub
              ((average d n f - d * ∑ j ∈ Finset.range n, f {j}) +
                d * (average d n (fun s => f (insert n s)) - f {n}))
              (d * average d n f)) ?_
            exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((n : ℝ)^2 * d^2 + d * ((n : ℝ) * d)) + d * ((n : ℝ) * d) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hd]
        exact add_le_add (add_le_add ih (mul_le_mul_of_nonneg_left hB hd))
          (mul_le_mul_of_nonneg_left hA hd)
      _ ≤ (↑(n + 1) : ℝ)^2 * d^2 := by
        push_cast
        nlinarith [sq_nonneg d]

private lemma singleton_sum (j m : ℕ) :
    (∑ t ∈ Finset.range m, (-1 : ℝ) ^ (({j} : Finset ℕ).filter (· < t)).card) =
      2 * (↑(min (j+1) m) : ℝ) - (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hj : j < m
    · have h₂ : min (j + 1) (m + 1) = j + 1 := min_eq_left (by omega)
      simp [Finset.filter_singleton, hj, h₂]
      ring
    · have h₁ : min (j + 1) m = m := min_eq_right (by omega)
      have h₂ : min (j + 1) (m + 1) = m + 1 := min_eq_right (by omega)
      simp [Finset.filter_singleton, hj, h₁, h₂]
      ring

private lemma tail_empty (n : ℕ) (e : ℝ) (he : 0 < e) :
    tailEvent n e ∅ = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht : (1 - e) * ((n : ℝ) + 1) < (n : ℝ) + 1 := by
    nlinarith [mul_pos he hn]
  simp [tailEvent, signedSum, abs_of_pos hn, not_le.mpr ht]

private lemma tail_singletons (n : ℕ) (e : ℝ) :
    (∑ j ∈ Finset.range n, tailEvent n e {j}) = (oneFlipPositions n e : ℝ) := by
  classical
  unfold oneFlipPositions
  calc
    _ = ∑ j ∈ (Finset.range n).filter (fun j : ℕ =>
          |2 * ((j : ℝ) + 1) - (n + 1)| ≤ (1 - e) * (n + 1)), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j + 1 ≤ n + 1 := by
        have := Finset.mem_range.mp hj
        omega
      simp [tailEvent, signedSum, singleton_sum, min_eq_left hj']
    _ = _ := by simp

private lemma interval_count (n : ℕ) (a b : ℝ) (ha : 0 < a)
    (hb : b < (n : ℝ) + 1) (hab : a ≤ b) :
    |(↑((Finset.range n).filter (fun j : ℕ =>
          a ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ b)).card : ℝ) - (b - a)| ≤ 2 := by
  let l : ℤ := ⌈a⌉
  let u : ℤ := ⌊b⌋
  have hmem (x : ℤ) : x ∈ Finset.Icc l u ↔ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := by
    rw [Finset.mem_Icc]
    exact and_congr Int.ceil_le Int.le_floor
  have hcard : ((Finset.range n).filter (fun j : ℕ =>
          a ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ b)).card = (Finset.Icc l u).card := by
    refine Finset.card_bij (fun j _ => (j : ℤ) + 1) ?_ ?_ ?_
    · intro j hj
      apply (hmem _).mpr
      exact_mod_cast (Finset.mem_filter.mp hj).2
    · intro j hj k hk heq
      omega
    · intro x hx
      obtain ⟨hxa, hxb⟩ := (hmem x).mp hx
      have hxpos : 0 < x := by exact_mod_cast ha.trans_le hxa
      have hxn : x < (n : ℤ) + 1 := by exact_mod_cast hxb.trans_lt hb
      let j : ℕ := (x - 1).toNat
      have hjx : (j : ℤ) + 1 = x := by
        dsimp [j]
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ x - 1)]
        omega
      have hjr : (j : ℝ) + 1 = (x : ℝ) := by exact_mod_cast hjx
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hjx⟩
      · omega
      · rw [hjr]
        exact ⟨hxa, hxb⟩
  have hl₁ : a ≤ (l : ℝ) := Int.le_ceil a
  have hl₂ : (l : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hu₁ : (u : ℝ) ≤ b := Int.floor_le b
  have hu₂ : b - 1 < (u : ℝ) := by
    have h := Int.lt_floor_add_one b
    linarith
  have hnonneg : 0 ≤ u + 1 - l := by
    have h : (-1 : ℝ) < (u : ℝ) + 1 - (l : ℝ) := by linarith
    have hi : (-1 : ℤ) < u + 1 - l := by exact_mod_cast h
    omega
  have hcast : ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
    rw [Int.card_Icc]
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcard, hcast, abs_le]
  constructor <;> linarith

private lemma oneFlip_estimate (n : ℕ) (e : ℝ) (he : 0 < e) (he' : e ≤ 1) :
    |(oneFlipPositions n e : ℝ) - ((n : ℝ) + 1) * (1 - e)| ≤ 2 := by
  let a : ℝ := e * ((n : ℝ) + 1) / 2
  let b : ℝ := ((n : ℝ) + 1) - a
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b < (n : ℝ) + 1 := by dsimp [b]; linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') hn.le]
  have hwidth : b - a = ((n : ℝ) + 1) * (1 - e) := by
    dsimp [a, b]
    ring
  have hfilter : ((Finset.range n).filter (fun j : ℕ =>
        |2 * ((j : ℝ) + 1) - (n + 1)| ≤ (1 - e) * (n + 1))) =
      (Finset.range n).filter (fun j : ℕ => a ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ b) := by
    ext j
    simp only [Finset.mem_filter, abs_le]
    apply and_congr_right
    intro _
    dsimp [a, b]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [oneFlipPositions, hfilter, ← hwidth]
  exact interval_count n a b ha hb hab

end OMA.Mo413145

theorem OMA.solution : type_of% @OMA.S_mo_413145.main := by
  intro n d e hd hd' he he'
  have hf (s : Finset ℕ) : 0 ≤ tailEvent n e s ∧ tailEvent n e s ≤ 1 := by
    unfold tailEvent
    split <;> norm_num
  have h₁ := OMA.Mo413145.average_first_order d hd hd' n (tailEvent n e) hf
    (OMA.Mo413145.tail_empty n e he)
  rw [OMA.Mo413145.tail_singletons] at h₁
  refine ⟨h₁, ?_⟩
  have h₂ := OMA.Mo413145.oneFlip_estimate n e he he'
  calc
    _ = |(average d n (tailEvent n e) - d * oneFlipPositions n e) +
        d * ((oneFlipPositions n e : ℝ) - ((n : ℝ) + 1) * (1 - e))| := by
      congr 1
      ring
    _ ≤ |average d n (tailEvent n e) - d * oneFlipPositions n e| +
        |d * ((oneFlipPositions n e : ℝ) - ((n : ℝ) + 1) * (1 - e))| := abs_add_le _ _
    _ ≤ (n : ℝ)^2 * d^2 + 2 * d := by
      rw [abs_mul, abs_of_nonneg hd, mul_comm 2 d]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hd)
