import OMAStatements.S_mo_372054

open OMA.S_mo_372054

namespace OMA.Mo372054Proof

def firstBit : List Bool → Bool
  | [] => true
  | a :: _ => a

def clean : List Bool → Prop
  | [] => True
  | a :: w => (a = true ∨ firstBit w = true) ∧ clean w

def small : List ℕ → Prop
  | [] => True
  | a :: l => a ≤ 1 ∧ small l

def leftBad : List Bool → Prop
  | true :: w => clean w
  | _ => False

def endClean (w : List Bool) : Prop :=
  clean w ∧ firstBit w.reverse = true

def otherBad : List Bool → Prop
  | false :: w => endClean (false :: w)
  | _ => False

lemma single_block (a : ℕ) : blockWitness (a + 1) true true := by
  exact ⟨a + 1, by omega, Or.inr ⟨rfl, rfl⟩, Or.inr rfl, by omega⟩

lemma sink_iff (a : ℕ) : blockWitness (a + 1) true false ↔ 1 ≤ a := by
  constructor
  · rintro ⟨d, _, hd, hi, _⟩
    have hi' : 2 ≤ d := by simpa using hi
    have hd' : d ≤ a + 1 := by
      rcases hd with h | ⟨_, h⟩ <;> omega
    omega
  · intro ha
    exact ⟨a + 1, by omega, Or.inr ⟨rfl, rfl⟩, Or.inl (by omega), by omega⟩

lemma nonsink_iff (a : ℕ) (source : Bool) :
    blockWitness (a + 1) false source ↔ 2 ≤ a := by
  constructor
  · rintro ⟨d, _, hd, _, hdim⟩
    have hd' : d < a + 1 := by simpa using hd
    omega
  · intro ha
    exact ⟨a, by omega, Or.inl (by omega), Or.inl ha, by omega⟩

lemma tail_iff (l : List ℕ) : ¬ hasWitness false l ↔ small l := by
  induction l with
  | nil => simp [hasWitness, small]
  | cons a l ih =>
    have ha : (¬ 2 ≤ a) ↔ a ≤ 1 := by omega
    simp only [hasWitness, not_or, nonsink_iff, ih, ha, small]

lemma firstBit_iff (w : List Bool) : (blocks w).1 = 0 ↔ firstBit w = true := by
  cases w with
  | nil => simp [blocks, firstBit]
  | cons a w => cases a <;> simp [blocks, firstBit]

lemma clean_blocks (w : List Bool) :
    clean w ↔ (blocks w).1 ≤ 1 ∧ small (blocks w).2 := by
  induction w with
  | nil => simp [clean, blocks, small]
  | cons a w ih =>
    cases a with
    | true => simp [clean, blocks, small, ih]
    | false =>
      have hc : clean (false :: w) ↔ firstBit w = true ∧ clean w := by
        simp [clean]
      rw [hc, ← firstBit_iff w, ih]
      change ((blocks w).1 = 0 ∧ (blocks w).1 ≤ 1 ∧ small (blocks w).2) ↔
        ((blocks w).1 + 1 ≤ 1 ∧ small (blocks w).2)
      constructor
      · rintro ⟨hz, _, hs⟩
        exact ⟨by omega, hs⟩
      · rintro ⟨hz, hs⟩
        exact ⟨by omega, by omega, hs⟩

lemma right_empty : rightUC [] := by
  change blockWitness (0 + 1) true true ∨ False
  exact Or.inl (single_block 0)

lemma not_right_iff (w : List Bool) : ¬ rightUC w ↔ leftBad w := by
  cases w with
  | nil => simp [right_empty, leftBad]
  | cons a w =>
    cases a with
    | false =>
      have hw (l : List ℕ) : hasWitness true (((blocks w).1 + 1) :: l) := by
        cases l with
        | nil => exact Or.inl (single_block ((blocks w).1 + 1))
        | cons b l => exact Or.inl ((sink_iff ((blocks w).1 + 1)).mpr (by omega))
      have hr : rightUC (false :: w) := hw (blocks w).2
      simp [hr, leftBad]
    | true =>
      change (¬ (blockWitness (0 + 1) true false ∨
        hasWitness false ((blocks w).1 :: (blocks w).2))) ↔ clean w
      have hn : ¬ blockWitness (0 + 1) true false := by
        rw [sink_iff] <;> omega
      rw [not_or, tail_iff, clean_blocks w]
      exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩

lemma reverse_nonempty {w : List Bool} (h : w ≠ []) : w.reverse ≠ [] := by
  intro hr
  have hh := congrArg (fun l : List Bool => l.reverse) hr
  exact h (by simpa using hh)

lemma firstBit_append (w l : List Bool) (h : w ≠ []) :
    firstBit (w ++ l) = firstBit w := by
  cases w with
  | nil => exact (h rfl).elim
  | cons a w => rfl

lemma firstBit_reverse_cons_cons (a b : Bool) (w : List Bool) :
    firstBit (a :: b :: w).reverse = firstBit (b :: w).reverse := by
  rw [List.reverse_cons]
  exact firstBit_append _ _ (reverse_nonempty (by simp))

lemma clean_append_singleton (w : List Bool) (a : Bool) :
    clean (w ++ [a]) ↔ clean w ∧ (firstBit w.reverse = true ∨ a = true) := by
  induction w with
  | nil => simp [clean, firstBit]
  | cons b w ih =>
    cases w with
    | nil => simp [clean, firstBit, List.reverse_cons]
    | cons c w =>
      change ((b = true ∨ c = true) ∧ clean ((c :: w) ++ [a])) ↔
        (((b = true ∨ c = true) ∧ clean (c :: w)) ∧
          (firstBit (b :: c :: w).reverse = true ∨ a = true))
      rw [ih, firstBit_reverse_cons_cons b c w] <;> tauto

lemma clean_reverse (w : List Bool) : clean w.reverse ↔ clean w := by
  induction w with
  | nil => simp [clean]
  | cons a w ih =>
    rw [List.reverse_cons, clean_append_singleton, ih, List.reverse_reverse]
    simp only [clean]
    tauto

lemma leftBad_nonempty {w : List Bool} (h : w ≠ []) :
    leftBad w ↔ firstBit w = true ∧ clean w := by
  cases w with
  | nil => exact (h rfl).elim
  | cons a w => cases a <;> simp [leftBad, firstBit, clean]

lemma not_right_reverse_iff (a : Bool) (w : List Bool) :
    ¬ rightUC (a :: w).reverse ↔ endClean (a :: w) := by
  have hn : (a :: w).reverse ≠ [] := reverse_nonempty (by simp)
  rw [not_right_iff, leftBad_nonempty hn]
  unfold endClean
  rw [clean_reverse] <;> tauto

lemma not_both_iff (w : List Bool) :
    ¬ bothUC w ↔ leftBad w ∨ otherBad w := by
  classical
  cases w with
  | nil => simp [bothUC, right_empty, leftBad, otherBad]
  | cons a w =>
    have hr := not_right_iff (a :: w)
    have hl := not_right_reverse_iff a w
    have hh : (leftBad (a :: w) ∨ endClean (a :: w)) ↔
        (leftBad (a :: w) ∨ otherBad (a :: w)) := by
      cases a with
      | false => simp [leftBad, otherBad]
      | true => simp [leftBad, otherBad, endClean, clean] <;> tauto
    unfold bothUC
    tauto

lemma bad_disjoint (w : List Bool) : ¬ (leftBad w ∧ otherBad w) := by
  cases w with
  | nil => simp [leftBad, otherBad]
  | cons a w => cases a <;> simp [leftBad, otherBad]

lemma right_partition (w : List Bool) :
    indicator (rightUC w) + indicator (leftBad w) = 1 := by
  classical
  by_cases h : rightUC w
  · have hn : ¬ leftBad w := fun hw => (not_right_iff w).mpr hw h
    simp [indicator, h, hn]
  · have hw := (not_right_iff w).mp h
    simp [indicator, h, hw]

lemma both_partition (w : List Bool) :
    indicator (bothUC w) + indicator (otherBad w) + indicator (leftBad w) = 1 := by
  classical
  have hb := not_both_iff w
  by_cases hl : leftBad w <;> by_cases hr : otherBad w
  · exact (bad_disjoint w ⟨hl, hr⟩).elim
  · have hn := hb.mpr (Or.inl hl)
    simp [indicator, hl, hr, hn]
  · have hn := hb.mpr (Or.inr hr)
    simp [indicator, hl, hr, hn]
  · have h : bothUC w := by tauto
    simp [indicator, hl, hr, h]

lemma clean_true (w : List Bool) : clean (true :: w) ↔ clean w := by
  simp [clean]

lemma clean_false_true (w : List Bool) : clean (false :: true :: w) ↔ clean w := by
  simp [clean, firstBit]

lemma clean_false_false (w : List Bool) : ¬ clean (false :: false :: w) := by
  simp [clean, firstBit]

lemma endClean_true (w : List Bool) : endClean (true :: w) ↔ endClean w := by
  cases w with
  | nil => simp [endClean, clean, firstBit, List.reverse_cons]
  | cons a w => simp only [endClean, firstBit_reverse_cons_cons, clean_true]

lemma endClean_false_true (w : List Bool) :
    endClean (false :: true :: w) ↔ endClean w := by
  have h : endClean (false :: true :: w) ↔ endClean (true :: w) := by
    unfold endClean
    rw [firstBit_reverse_cons_cons false true w]
    simp [clean, firstBit]
  exact h.trans (endClean_true w)

lemma endClean_false_false (w : List Bool) : ¬ endClean (false :: false :: w) := by
  intro h
  exact clean_false_false w h.1

lemma sum_congr (n : ℕ) {f g : List Bool → ℕ} (h : ∀ w, f w = g w) :
    wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    change wordSum n (fun w => f (true :: w)) + wordSum n (fun w => f (false :: w)) =
      wordSum n (fun w => g (true :: w)) + wordSum n (fun w => g (false :: w))
    apply congrArg₂ Nat.add
    · apply ih
      intro w
      exact h (true :: w)
    · apply ih
      intro w
      exact h (false :: w)

lemma sum_add (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change wordSum n (fun w => f (true :: w) + g (true :: w)) +
        wordSum n (fun w => f (false :: w) + g (false :: w)) =
      (wordSum n (fun w => f (true :: w)) + wordSum n (fun w => f (false :: w))) +
        (wordSum n (fun w => g (true :: w)) + wordSum n (fun w => g (false :: w)))
    rw [ih (fun w => f (true :: w)) (fun w => g (true :: w)),
      ih (fun w => f (false :: w)) (fun w => g (false :: w))] <;> omega

lemma sum_zero (n : ℕ) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordSum, ih, Nat.zero_add]

lemma sum_one (n : ℕ) : wordSum n (fun _ => 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordSum n (fun _ => 1) + wordSum n (fun _ => 1) = 2 ^ (n + 1)
    rw [ih, pow_succ] <;> omega

lemma indicator_iff {p q : Prop} (h : p ↔ q) : indicator p = indicator q :=
  congrArg indicator (propext h)

lemma indicator_false : indicator False = 0 := by
  simp [indicator]

lemma count_false_prefix (p : List Bool → Prop)
    (ht : ∀ w, p (false :: true :: w) ↔ p w)
    (hf : ∀ w, ¬ p (false :: false :: w)) (n : ℕ) :
    wordSum (n + 1) (fun w => indicator (p (false :: w))) =
      wordSum n (fun w => indicator (p w)) := by
  have et : wordSum n (fun w => indicator (p (false :: true :: w))) =
      wordSum n (fun w => indicator (p w)) := by
    apply sum_congr
    intro w
    exact indicator_iff (ht w)
  have ef : wordSum n (fun w => indicator (p (false :: false :: w))) = 0 := by
    calc
      _ = wordSum n (fun _ => 0) := by
        apply sum_congr
        intro w
        simp [indicator, hf w]
      _ = 0 := sum_zero n
  change wordSum n (fun w => indicator (p (false :: true :: w))) +
    wordSum n (fun w => indicator (p (false :: false :: w))) = _
  rw [et, ef, Nat.add_zero]

lemma count_step (p : List Bool → Prop)
    (ht : ∀ w, p (true :: w) ↔ p w)
    (hft : ∀ w, p (false :: true :: w) ↔ p w)
    (hff : ∀ w, ¬ p (false :: false :: w)) (n : ℕ) :
    wordSum (n + 2) (fun w => indicator (p w)) =
      wordSum (n + 1) (fun w => indicator (p w)) +
        wordSum n (fun w => indicator (p w)) := by
  have et : wordSum (n + 1) (fun w => indicator (p (true :: w))) =
      wordSum (n + 1) (fun w => indicator (p w)) := by
    apply sum_congr
    intro w
    exact indicator_iff (ht w)
  change wordSum (n + 1) (fun w => indicator (p (true :: w))) +
    wordSum (n + 1) (fun w => indicator (p (false :: w))) = _
  rw [et, count_false_prefix p hft hff n]

lemma count_fib (p : List Bool → Prop) (base : ℕ)
    (ht : ∀ w, p (true :: w) ↔ p w)
    (hft : ∀ w, p (false :: true :: w) ↔ p w)
    (hff : ∀ w, ¬ p (false :: false :: w))
    (h0 : wordSum 0 (fun w => indicator (p w)) = Nat.fib base)
    (h1 : wordSum 1 (fun w => indicator (p w)) = Nat.fib (base + 1)) (n : ℕ) :
    wordSum n (fun w => indicator (p w)) = Nat.fib (base + n) := by
  have hpair (j : ℕ) :
      wordSum j (fun w => indicator (p w)) = Nat.fib (base + j) ∧
      wordSum (j + 1) (fun w => indicator (p w)) = Nat.fib (base + j + 1) := by
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change wordSum (j + 2) (fun w => indicator (p w)) = Nat.fib (base + j + 2)
      rw [count_step p ht hft hff j, ih.1, ih.2, Nat.fib_add_two (n := base + j)]
      exact Nat.add_comm _ _
  exact (hpair n).1

lemma count_clean (n : ℕ) :
    wordSum n (fun w => indicator (clean w)) = Nat.fib (n + 2) := by
  rw [Nat.add_comm n 2]
  refine count_fib clean 2 clean_true clean_false_true clean_false_false ?_ ?_ n
  · simp [wordSum, indicator, clean]
  · change wordSum 1 (fun w => indicator (clean w)) = Nat.fib (1 + 2)
    rw [Nat.fib_add_two (n := 1)]
    simp [wordSum, indicator, clean, firstBit]

lemma count_end (n : ℕ) :
    wordSum n (fun w => indicator (endClean w)) = Nat.fib (n + 1) := by
  rw [Nat.add_comm n 1]
  refine count_fib endClean 1 endClean_true endClean_false_true endClean_false_false ?_ ?_ n
  · simp [wordSum, indicator, endClean, clean, firstBit]
  · simp [wordSum, indicator, endClean, clean, firstBit, List.reverse_cons]

lemma count_left (n : ℕ) :
    wordSum (n + 1) (fun w => indicator (leftBad w)) = Nat.fib (n + 2) := by
  change wordSum n (fun w => indicator (clean w)) +
    wordSum n (fun _ => indicator False) = _
  simp only [indicator_false, sum_zero, Nat.add_zero, count_clean]

lemma count_other (n : ℕ) :
    wordSum (n + 2) (fun w => indicator (otherBad w)) = Nat.fib (n + 1) := by
  change wordSum (n + 1) (fun _ => indicator False) +
    wordSum (n + 1) (fun w => indicator (endClean (false :: w))) = _
  rw [count_false_prefix endClean endClean_false_true endClean_false_false n]
  simp only [indicator_false, sum_zero, Nat.zero_add, count_end]

end OMA.Mo372054Proof

open OMA.Mo372054Proof

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
    have hs : wordSum (k + 1) (fun w => indicator (rightUC w) + indicator (leftBad w)) =
        2 ^ (k + 1) :=
      (sum_congr (k + 1) right_partition).trans (sum_one (k + 1))
    rw [sum_add (k + 1) (fun w => indicator (rightUC w)) (fun w => indicator (leftBad w)),
      count_left k] at hs
    exact hs
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 1 = k + 3 by omega]
    have hs : wordSum (k + 2)
        (fun w => indicator (bothUC w) + indicator (otherBad w) + indicator (leftBad w)) =
        2 ^ (k + 2) :=
      (sum_congr (k + 2) both_partition).trans (sum_one (k + 2))
    rw [sum_add (k + 2) (fun w => indicator (bothUC w) + indicator (otherBad w))
        (fun w => indicator (leftBad w)),
      sum_add (k + 2) (fun w => indicator (bothUC w)) (fun w => indicator (otherBad w)),
      count_other k, count_left (k + 1)] at hs
    exact hs
