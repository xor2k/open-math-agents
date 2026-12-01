import OMAStatements.S_mo_500282

open OMA.S_mo_500282
open scoped BigOperators

namespace OMA.AffineLength

private def offset {k : ℕ} (i j : Fin (k + 2)) : ℤ :=
  if j < i then 1 else 0

-- Signed count of affine hyperplanes between the base window and the given window.
private def crossing {k : ℕ} (v : Fin (k + 2) → ℤ) (i j : Fin (k + 2)) : ℤ :=
  (v j - v i) / ((k + 2 : ℕ) : ℤ) + offset i j

private theorem base_div {k : ℕ} (i j : Fin (k + 2)) :
    (basePoint k j - basePoint k i) / ((k + 2 : ℕ) : ℤ) = -offset i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold basePoint offset
  split <;> rename_i h
  all_goals simp only [Fin.lt_def] at h
  · simpa using Int.ediv_eq_neg_one_of_neg_of_le
      (a := (j.val : ℤ) - i.val) (b := ((k + 2 : ℕ) : ℤ)) (by omega) (by omega)
  · simpa using Int.ediv_eq_zero_of_lt
      (a := (j.val : ℤ) - i.val) (b := ((k + 2 : ℕ) : ℤ)) (by omega) (by omega)

private theorem div_shift {n : ℤ} (hn : n ≠ 0) (a b c d : ℤ) :
    (n * b + d - (n * a + c)) / n = b - a + (d - c) / n := by
  rw [show n * b + d - (n * a + c) = (d - c) + n * (b - a) by ring,
    Int.add_mul_ediv_left _ _ hn, add_comm]

private theorem crossing_act {k : ℕ} (w : Weyl k) (v : Fin (k + 2) → ℤ) (i j : Fin (k + 2)) :
    crossing (act w v) i j =
      crossing (act w (basePoint k)) i j + crossing v (w.val.2 i) (w.val.2 j) := by
  simp only [crossing, act, div_shift (by positivity : (((k + 2 : ℕ) : ℤ)) ≠ 0), base_div]
  ring

private theorem crossing_window {k : ℕ} (w : Weyl k) (i j : Fin (k + 2)) :
    crossing (act w (basePoint k)) i j =
      w.val.1 j - w.val.1 i + offset i j - offset (w.val.2 i) (w.val.2 j) := by
  simp only [crossing, act, div_shift (by positivity : (((k + 2 : ℕ) : ℤ)) ≠ 0), base_div]
  ring

private theorem crossing_base {k : ℕ} (i j : Fin (k + 2)) :
    crossing (basePoint k) i j = 0 := by
  rw [crossing, base_div, neg_add_cancel]

private theorem offset_total {k : ℕ} {i j : Fin (k + 2)} (h : i ≠ j) :
    offset i j + offset j i = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [offset, h, h.not_gt]

private theorem crossing_swap {k : ℕ} (w : Weyl k) {i j : Fin (k + 2)} (h : i ≠ j) :
    crossing (act w (basePoint k)) j i = -crossing (act w (basePoint k)) i j := by
  rw [crossing_window, crossing_window]
  have h₁ := offset_total h
  have h₂ := offset_total (w.val.2.injective.ne h)
  omega

private theorem window_mod {k : ℕ} (w : Weyl k) (i : Fin (k + 2)) :
    act w (basePoint k) i % ((k + 2 : ℕ) : ℤ) = (w.val.2 i).val := by
  unfold act basePoint
  rw [Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (w.val.2 i).isLt)

private theorem residues_injective {k : ℕ} (w : Weyl k) :
    Function.Injective (fun i => act w (basePoint k) i % ((k + 2 : ℕ) : ℤ)) := by
  intro i j h
  dsimp only at h
  rw [window_mod, window_mod] at h
  exact w.val.2.injective (Fin.ext (by exact_mod_cast h))

private theorem window_injective {k : ℕ} (w : Weyl k) :
    Function.Injective (act w (basePoint k)) := by
  intro i j h
  exact residues_injective w (congrArg (· % ((k + 2 : ℕ) : ℤ)) h)

private theorem crossing_nonneg {k : ℕ} {v : Fin (k + 2) → ℤ} {i j : Fin (k + 2)}
    (h : v i ≤ v j) : 0 ≤ crossing v i j :=
  add_nonneg (Int.ediv_nonneg (sub_nonneg.mpr h) (by positivity)) (by
    simp only [offset]
    split <;> omega)

private theorem compose_window {k : ℕ} (x y : Weyl k) :
    ∃ w : Weyl k, act w (basePoint k) = act x (act y (basePoint k)) := by
  refine ⟨⟨⟨fun i => x.val.1 i + y.val.1 (x.val.2 i), x.val.2.trans y.val.2⟩, ?_⟩, ?_⟩
  · change (∑ i, (x.val.1 i + y.val.1 (x.val.2 i))) = 0
    rw [Finset.sum_add_distrib, Equiv.sum_comp x.val.2 y.val.1, x.property, y.property, add_zero]
  · funext i
    simp only [act, Equiv.trans_apply]
    ring

private def doubledLength {k : ℕ} (v : Fin (k + 2) → ℤ) : ℕ :=
  ∑ p : Fin (k + 2) × Fin (k + 2), (crossing v p.1 p.2).natAbs

private theorem sum_pair_perm {k : ℕ} (p : Equiv.Perm (Fin (k + 2)))
    (f : Fin (k + 2) × Fin (k + 2) → ℕ) :
    (∑ a : Fin (k + 2) × Fin (k + 2), f (p a.1, p a.2)) = ∑ a, f a :=
  (Equiv.prodCongr p p).sum_comp f

private theorem next_val {k : ℕ} (i : Fin (k + 2)) :
    (i + 1).val = if i.val + 1 = k + 2 then 0 else i.val + 1 := by
  have hi := i.isLt
  rw [Fin.val_add]
  change (i.val + 1) % (k + 2) = _
  split <;> rename_i h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem next_ne {k : ℕ} (i : Fin (k + 2)) : i + 1 ≠ i := by
  intro e
  have he := congrArg Fin.val e
  rw [next_val] at he
  split at he <;> omega

private def stepWindow {k : ℕ} (i : Fin (k + 2)) : Weyl k :=
  let t : ℤ := if i.val + 1 = k + 2 then 1 else 0
  ⟨⟨fun j => (if j = i then t else 0) - (if j = i + 1 then t else 0),
    Equiv.swap i (i + 1)⟩, by simp [Finset.sum_sub_distrib]⟩

private theorem step_act {k : ℕ} (i : Fin (k + 2)) (v : Fin (k + 2) → ℤ) :
    act (stepWindow i) v = simpleStep i v := by
  funext j
  have hi := next_ne i
  simp only [stepWindow, act, simpleStep, Equiv.swap_apply_def]
  by_cases a : j = i
  · subst j
    simp only [if_neg (Ne.symm hi), sub_zero]
    split_ifs <;> simp [add_comm]
  · by_cases b : j = i + 1
    · subst j
      simp only [if_neg hi, zero_sub]
      split_ifs <;> simp [sub_eq_add_neg, add_comm]
    · simp [a, b]

private theorem step_involutive {k : ℕ} (i : Fin (k + 2)) (v : Fin (k + 2) → ℤ) :
    simpleStep i (simpleStep i v) = v := by
  funext j
  have hi := next_ne i
  by_cases a : j = i
  · subst j
    simp [simpleStep, hi]
  · by_cases b : j = i + 1
    · subst j
      simp [simpleStep, hi]
    · simp [simpleStep, a, b]

-- A simple reflection crosses only the hyperplane of its adjacent pair.
private theorem step_crossing {k : ℕ} (i a b : Fin (k + 2)) :
    crossing (act (stepWindow i) (basePoint k)) a b =
      if (a, b) = (i, i + 1) then -1 else if (a, b) = (i + 1, i) then 1 else 0 := by
  have hn := next_ne i
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hv := next_val i
  rw [crossing_window]
  simp only [stepWindow, Equiv.swap_apply_def, Prod.mk.injEq]
  by_cases ai : a = i <;> by_cases an : a = i + 1 <;>
    by_cases bi : b = i <;> by_cases bn : b = i + 1
  all_goals try (exfalso; exact hn (an.symm.trans ai))
  all_goals try (exfalso; exact hn (bn.symm.trans bi))
  all_goals simp only [ai, an, bi, bn, if_true, if_false, true_and, false_and, and_false]
  all_goals
    have eai : a.val = i.val ↔ a = i := ⟨Fin.ext, congrArg Fin.val⟩
    have ean : a.val = (i + 1).val ↔ a = i + 1 := ⟨Fin.ext, congrArg Fin.val⟩
    have ebi : b.val = i.val ↔ b = i := ⟨Fin.ext, congrArg Fin.val⟩
    have ebn : b.val = (i + 1).val ↔ b = i + 1 := ⟨Fin.ext, congrArg Fin.val⟩
    simp only [← eai, ← ean, ← ebi, ← ebn] at ai an bi bn
    simp only [offset, Fin.lt_def]
    split_ifs at hv ⊢ <;> omega

private def edgePair {k : ℕ} (i : Fin (k + 2)) (p : Fin (k + 2) × Fin (k + 2)) : ℕ :=
  (if p = (i, i + 1) then 1 else 0) + (if p = (i + 1, i) then 1 else 0)

private theorem edgePair_sum {k : ℕ} (i : Fin (k + 2)) :
    ∑ p, edgePair i p = 2 := by
  simp [edgePair, Finset.sum_add_distrib]

private theorem step_abs {k : ℕ} (i a b : Fin (k + 2)) :
    (crossing (act (stepWindow i) (basePoint k)) a b).natAbs = edgePair i (a, b) := by
  rw [step_crossing]
  unfold edgePair
  have hn := next_ne i
  split_ifs with h h' <;> simp_all [Prod.mk.injEq]

private theorem step_bound {k : ℕ} (v : Fin (k + 2) → ℤ) (i : Fin (k + 2)) :
    doubledLength (simpleStep i v) ≤ doubledLength v + 2 := by

  conv_rhs => arg 2; rw [← edgePair_sum i]
  rw [← step_act, doubledLength, doubledLength,
    ← sum_pair_perm (stepWindow i).val.2 (fun p => (crossing v p.1 p.2).natAbs),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [crossing_act, ← step_abs i p.1 p.2, add_comm]
  exact Int.natAbs_add_le _ _

private theorem step_descends {k : ℕ} (w : Weyl k) (i : Fin (k + 2))
    (h : crossing (act w (basePoint k)) i (i + 1) < 0) :
    doubledLength (simpleStep i (act w (basePoint k))) + 2 =
      doubledLength (act w (basePoint k)) := by
  let v := act w (basePoint k)
  let p := (stepWindow i).val.2
  change doubledLength (simpleStep i v) + 2 = doubledLength v
  conv_lhs => arg 2; rw [← edgePair_sum i]
  rw [← step_act, doubledLength, doubledLength, ← Finset.sum_add_distrib,
    ← sum_pair_perm p (fun q => (crossing v q.1 q.2).natAbs)]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [crossing_act, step_crossing]
  unfold edgePair
  have hn := next_ne i
  by_cases hab : (a, b) = (i, i + 1)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj hab
    subst a
    subst b
    have hs := crossing_swap w (Ne.symm hn)
    simp only [show (i, i + 1) ≠ (i + 1, i) from fun e => hn (Prod.mk.inj e).2,
      if_false, add_zero]
    change (-1 + crossing v (Equiv.swap i (i + 1) i) (Equiv.swap i (i + 1) (i + 1))).natAbs + 1 =
      (crossing v (Equiv.swap i (i + 1) i) (Equiv.swap i (i + 1) (i + 1))).natAbs
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    change crossing v (i + 1) i = -crossing v i (i + 1) at hs
    change crossing v i (i + 1) < 0 at h
    omega
  · by_cases hba : (a, b) = (i + 1, i)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hba
      subst a
      subst b
      simp only [if_neg hab, zero_add]
      change (1 + crossing v (Equiv.swap i (i + 1) (i + 1)) (Equiv.swap i (i + 1) i)).natAbs + 1 =
        (crossing v (Equiv.swap i (i + 1) (i + 1)) (Equiv.swap i (i + 1) i)).natAbs
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      change crossing v i (i + 1) < 0 at h
      omega
    · simp [hab, hba, p]

private theorem window_sum {k : ℕ} (w : Weyl k) :
    ∑ i, act w (basePoint k) i = ∑ i, basePoint k i := by
  simp only [act, Finset.sum_add_distrib, ← Finset.mul_sum, w.property,
    mul_zero, zero_add]
  exact Equiv.sum_comp w.val.2 (basePoint k)

-- An increasing window of span less than the period has consecutive entries.
private theorem base_of_no_descent {k : ℕ} (w : Weyl k)
    (h : ∀ i, 0 ≤ crossing (act w (basePoint k)) i (i + 1)) :
    act w (basePoint k) = basePoint k := by
  let v := act w (basePoint k)
  let n : ℤ := ((k + 2 : ℕ) : ℤ)
  let last : Fin (k + 2) := Fin.last (k + 1)
  have hn : 0 < n := by dsimp [n]; positivity
  have adj (i : Fin (k + 2)) : -(offset i (i + 1)) * n ≤ v (i + 1) - v i := by
    have hi := h i
    change 0 ≤ (v (i + 1) - v i) / n + offset i (i + 1) at hi
    exact (Int.le_ediv_iff_mul_le hn).mp (by omega)
  have hlast : last + 1 = 0 := by
    apply Fin.ext
    rw [next_val]
    simp [last]
  have span : v last ≤ v 0 + n := by
    have hs := adj last
    rw [hlast] at hs
    have hp : (0 : Fin (k + 2)) < last := by
      change 0 < k + 1
      omega
    simp only [offset, if_pos hp, neg_mul, one_mul] at hs
    omega
  have span' : v last < v 0 + n := by
    refine lt_of_le_of_ne span (fun e => ?_)
    have hm : v last % n = v 0 % n := by
      rw [e, Int.add_emod_right]
    have he := residues_injective w hm
    have hv := congrArg Fin.val he
    change k + 1 = 0 at hv
    omega
  let d : Fin (k + 2) → ℤ := fun i => v i - i.val
  have dm : Monotone d := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi : (i.castSucc : Fin (k + 2)) + 1 = i.succ := by
      apply Fin.ext
      rw [next_val]
      have := i.isLt
      change (if i.val + 1 = k + 2 then 0 else i.val + 1) = i.val + 1
      rw [if_neg (by omega)]
    have hb := adj i.castSucc
    rw [hi] at hb
    have hc : ¬ i.succ < i.castSucc := by
      change ¬ i.val + 1 < i.val
      omega
    simp only [offset, if_neg hc, neg_zero, zero_mul] at hb
    have hd := window_injective w (a₁ := i.castSucc) (a₂ := i.succ)
    have hne : v i.castSucc ≠ v i.succ := by
      intro e
      have hv := congrArg Fin.val (hd e)
      change i.val = i.val + 1 at hv
      omega
    change v i.castSucc - (i.val : ℤ) ≤ v i.succ - ((i.val + 1 : ℕ) : ℤ)
    omega
  have hl : d last ≤ d 0 := by
    change v last - ((k + 1 : ℕ) : ℤ) ≤ v 0 - (0 : ℤ)
    dsimp [n] at span'
    omega
  have hc (i : Fin (k + 2)) : d i = d 0 :=
    le_antisymm ((dm (Fin.le_last i)).trans hl) (dm (Fin.zero_le i))
  have he (i : Fin (k + 2)) : v i = d 0 + basePoint k i := by
    have := hc i
    change v i - (i.val : ℤ) = d 0 at this
    unfold basePoint
    omega
  have hz : d 0 = 0 := by
    have hs := window_sum w
    change ∑ i, v i = ∑ i, basePoint k i at hs
    simp_rw [he] at hs
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp (add_right_cancel (hs.trans (zero_add _).symm))).resolve_left
      (by positivity)
  funext i
  change v i = basePoint k i
  rw [he, hz, zero_add]

private theorem word_bound {k : ℕ} (l : List (Fin (k + 2))) :
    doubledLength (l.foldr (simpleStep (k := k)) (basePoint k)) ≤ 2 * l.length := by
  induction l with
  | nil => simp [doubledLength, crossing_base]
  | cons i l ih =>
    simp only [List.foldr_cons, List.length_cons]
    have := step_bound (l.foldr (simpleStep (k := k)) (basePoint k)) i
    omega

private theorem shortest_word {k : ℕ} (w : Weyl k) :
    ∃ l : List (Fin (k + 2)), l.foldr (simpleStep (k := k)) (basePoint k) =
      act w (basePoint k) ∧ doubledLength (act w (basePoint k)) = 2 * l.length := by
  generalize he : doubledLength (act w (basePoint k)) = d
  induction d using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases h : ∀ i, 0 ≤ crossing (act w (basePoint k)) i (i + 1)
    · have hbase := base_of_no_descent w h
      refine ⟨[], hbase.symm, ?_⟩
      rw [← he, hbase]
      simp [doubledLength, crossing_base]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨u, hu⟩ := compose_window (stepWindow i) w
      rw [step_act] at hu
      have hd := step_descends w i hi
      rw [← hu, he] at hd
      obtain ⟨l, hl, hlen⟩ := ih _ (by omega) u rfl
      refine ⟨i :: l, ?_, ?_⟩
      · simp only [List.foldr_cons, hl, hu, step_involutive]
      · simp only [List.length_cons]
        omega

private theorem length_formula {k : ℕ} (w : Weyl k) :
    doubledLength (act w (basePoint k)) = 2 * wordLengthAt (act w (basePoint k)) := by
  obtain ⟨l, hl, hlen⟩ := shortest_word w
  have hm : l.length ∈ {m : ℕ | ∃ l' : List (Fin (k + 2)), l'.length = m ∧
      l'.foldr (simpleStep (k := k)) (basePoint k) = act w (basePoint k)} :=
    ⟨l, rfl, hl⟩
  have hle : wordLengthAt (act w (basePoint k)) ≤ l.length := Nat.sInf_le hm
  obtain ⟨l', hlen', hl'⟩ := Nat.sInf_mem ⟨l.length, hm⟩
  have hbound := word_bound l'
  rw [hl', hlen'] at hbound
  change doubledLength (act w (basePoint k)) ≤ 2 * wordLengthAt (act w (basePoint k)) at hbound
  omega

private theorem offset_bounds {k : ℕ} (i j : Fin (k + 2)) :
    0 ≤ offset i j ∧ offset i j ≤ 1 := by
  unfold offset
  split <;> omega

private theorem crossing_diag {k : ℕ} (v : Fin (k + 2) → ℤ) (i : Fin (k + 2)) :
    crossing v i i = 0 := by
  simp [crossing, offset]

-- Match the coordinate orders and use a translation with strictly increasing
-- entries in their common order.
private theorem aligned_middle {k : ℕ} (x y : Weyl k) :
    ∃ z : Weyl k, doubledLength (act x (act z (act y (basePoint k)))) =
      doubledLength (act x (basePoint k)) + doubledLength (act y (basePoint k)) +
        doubledLength (act z (basePoint k)) := by
  let p := x.val.2
  let f := act x (basePoint k) ∘ p.symm
  let g := act y (basePoint k)
  let r := (Tuple.sort f).symm
  let q := r.trans (Tuple.sort g)
  let n : ℤ := ((k + 2 : ℕ) : ℤ)
  let c : ℤ := ∑ a : Fin (k + 2), (r a).val
  let t (a : Fin (k + 2)) : ℤ := n * (r a).val - c
  have ht : ∑ a, t a = 0 := by
    simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n, c, sub_self]
  let z : Weyl k := ⟨⟨t, q⟩, ht⟩
  refine ⟨z, ?_⟩
  let v := act x (basePoint k)
  let u := act z (basePoint k)
  have nonneg {i j : Fin (k + 2)} (h : r (p i) < r (p j)) :
      0 ≤ crossing v i j ∧ 0 ≤ crossing u (p i) (p j) ∧
        0 ≤ crossing g (q (p i)) (q (p j)) := by
    have hf := Tuple.monotone_sort f h.le
    have hg := Tuple.monotone_sort g h.le
    refine ⟨crossing_nonneg ?_, ?_, crossing_nonneg hg⟩
    · simpa [r, f, Function.comp_def, v] using hf
    · change 0 ≤ crossing (act z (basePoint k)) (p i) (p j)
      rw [crossing_window]
      change 0 ≤ t (p j) - t (p i) + offset (p i) (p j) - offset (q (p i)) (q (p j))
      have hr : 1 ≤ ((r (p j)).val : ℤ) - (r (p i)).val := by
        change (r (p i)).val < (r (p j)).val at h
        omega
      have hn : 0 ≤ n := by dsimp [n]; positivity
      have hh := mul_le_mul_of_nonneg_left hr hn
      rw [mul_one, mul_sub] at hh
      have h₁ := (offset_bounds (p i) (p j)).1
      have h₂ := (offset_bounds (q (p i)) (q (p j))).2
      have h₃ : 1 ≤ n := by dsimp [n]; omega
      dsimp only [t]
      omega
  have pointwise (i j : Fin (k + 2)) :
      (crossing (act x (act z g)) i j).natAbs =
        (crossing v i j).natAbs + (crossing g (q (p i)) (q (p j))).natAbs +
          (crossing u (p i) (p j)).natAbs := by
    rw [crossing_act x (act z g) i j, crossing_act z g (p i) (p j)]
    change (crossing v i j + (crossing u (p i) (p j) +
      crossing g (q (p i)) (q (p j)))).natAbs = _
    rcases lt_trichotomy (r (p i)) (r (p j)) with h | h | h
    · obtain ⟨h₁, h₂, h₃⟩ := nonneg h
      omega
    · have he := p.injective (r.injective h)
      subst j
      simp [crossing_diag]
    · obtain ⟨h₁, h₂, h₃⟩ := nonneg h
      have he : i ≠ j := by
        intro e
        subst j
        exact lt_irrefl _ h
      have h₄ := crossing_swap x he
      have h₅ := crossing_swap z (p.injective.ne he)
      have h₆ := crossing_swap y (q.injective.ne (p.injective.ne he))
      change crossing v j i = -crossing v i j at h₄
      change crossing u (p j) (p i) = -crossing u (p i) (p j) at h₅
      change crossing g (q (p j)) (q (p i)) = -crossing g (q (p i)) (q (p j)) at h₆
      omega
  change doubledLength (act x (act z g)) = doubledLength v + doubledLength g + doubledLength u
  unfold doubledLength
  calc
    _ = ∑ a : Fin (k + 2) × Fin (k + 2),
        ((crossing v a.1 a.2).natAbs + (crossing g (q (p a.1)) (q (p a.2))).natAbs +
          (crossing u (p a.1) (p a.2)).natAbs) :=
      Finset.sum_congr rfl fun a _ => pointwise a.1 a.2
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ a : Fin (k + 2) × Fin (k + 2), (crossing g (q (p a.1)) (q (p a.2))).natAbs) =
          ∑ a : Fin (k + 2) × Fin (k + 2), (crossing g a.1 a.2).natAbs from
        sum_pair_perm (p.trans q) (fun a => (crossing g a.1 a.2).natAbs),
        show (∑ a : Fin (k + 2) × Fin (k + 2), (crossing u (p a.1) (p a.2)).natAbs) =
          ∑ a : Fin (k + 2) × Fin (k + 2), (crossing u a.1 a.2).natAbs from
        sum_pair_perm p (fun a => (crossing u a.1 a.2).natAbs)]

end OMA.AffineLength

open OMA.AffineLength in
theorem OMA.solution : type_of% @OMA.S_mo_500282.main := by
  intro k x y
  obtain ⟨z, hz⟩ := aligned_middle x y
  refine ⟨z, ?_⟩
  obtain ⟨u, hu⟩ := compose_window z y
  obtain ⟨w, hw⟩ := compose_window x u
  rw [← hu] at hz ⊢
  rw [← hw] at hz ⊢
  rw [length_formula w, length_formula x, length_formula y, length_formula z] at hz
  omega
