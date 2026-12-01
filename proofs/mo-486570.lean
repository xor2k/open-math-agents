import OMAStatements.S_mo_486570

open OMA.S_mo_486570

private def rankFormula : ℕ → F
  | 0 => .bot
  | k + 1 => .disj (.imp (.var k) (rankFormula k)) (.var k)

private lemma ev_rankFormula_succ {m : ℕ} (w : ℕ → C m) (k : ℕ) :
    ev w (rankFormula (k + 1)) =
      if ev w (rankFormula k) < w k then w k else ⊤ := by
  by_cases h : ev w (rankFormula k) < w k
  · simp [rankFormula, ev, gi, h, not_le.mpr h, max_eq_right h.le]
  · simp [rankFormula, ev, gi, h, le_of_not_gt h]

private lemma ev_rankFormula_mono {m : ℕ} (w : ℕ → C m) :
    Monotone (fun k => ev w (rankFormula k)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [ev_rankFormula_succ]
  split_ifs with h
  · exact h.le
  · exact le_top

private def rankTerm {n : ℕ} (i : C n) : F :=
  if i = ⊤ then .imp .bot .bot else rankFormula i.val

private lemma ev_rankTerm_top {n m : ℕ} (w : ℕ → C m) :
    ev w (rankTerm (⊤ : C n)) = ⊤ := by
  simp [rankTerm, ev, gi]

private lemma ev_rankTerm_zero {n m : ℕ} (w : ℕ → C m) :
    ev w (rankTerm (0 : C n)) = 0 := by
  have h : (0 : C n) ≠ ⊤ := bot_ne_top
  simp [rankTerm, h, rankFormula, ev]

/- A strict increase of ranks gives a strict increase of values or a collapse to top. -/
private lemma ev_rankTerm_lt_or_top {n m : ℕ} (w : ℕ → C m) {i j : C n} (hij : i < j) :
    ev w (rankTerm i) < ev w (rankTerm j) ∨ ev w (rankTerm i) = ⊤ := by
  by_cases hi : ev w (rankTerm i) = ⊤
  · exact Or.inr hi
  left
  have hit : i ≠ ⊤ := ne_top_of_lt hij
  by_cases hjt : j = ⊤
  · rw [hjt, ev_rankTerm_top]
    exact lt_top_iff_ne_top.mpr hi
  simp only [rankTerm, if_neg hit, if_neg hjt] at hi ⊢
  have hstep : ev w (rankFormula i.val) < ev w (rankFormula (i.val + 1)) := by
    rw [ev_rankFormula_succ]
    split_ifs with h
    · exact h
    · exact lt_top_iff_ne_top.mpr hi
  exact hstep.trans_le (ev_rankFormula_mono w (Nat.succ_le_of_lt (Fin.lt_def.mp hij)))

private lemma ev_rankTerm_mono {n m : ℕ} (w : ℕ → C m) :
    Monotone (fun i : C n => ev w (rankTerm i)) := by
  intro i j hij
  change ev w (rankTerm i) ≤ ev w (rankTerm j)
  by_cases hj : j = ⊤
  · rw [hj, ev_rankTerm_top]
    exact le_top
  have hi : i ≠ ⊤ := ne_top_of_le_ne_top hj hij
  simp only [rankTerm, if_neg hi, if_neg hj]
  exact ev_rankFormula_mono w (Fin.le_def.mp hij)

private lemma ev_rankTerm_gi {n m : ℕ} (w : ℕ → C m) (i j : C n) :
    ev w (rankTerm (gi i j)) = gi (ev w (rankTerm i)) (ev w (rankTerm j)) := by
  by_cases hij : i ≤ j
  · rw [gi, if_pos hij, ev_rankTerm_top, gi, if_pos (ev_rankTerm_mono w hij)]
  have hji : j < i := lt_of_not_ge hij
  rw [gi, if_neg hij, gi]
  rcases ev_rankTerm_lt_or_top w hji with h | h
  · rw [if_neg (not_le.mpr h)]
  · rw [h, if_pos le_top]

private lemma ev_sub_rankTerm {n m : ℕ} (v : ℕ → C n) (w : ℕ → C m) (p : F) :
    ev w (sub (fun x => rankTerm (v x)) p) = ev w (rankTerm (ev v p)) := by
  induction p with
  | var x => rfl
  | bot => exact (ev_rankTerm_zero w).symm
  | conj p q ihp ihq =>
    simp only [sub, ev, ihp, ihq]
    exact (ev_rankTerm_mono w).map_min.symm
  | disj p q ihp ihq =>
    simp only [sub, ev, ihp, ihq]
    exact (ev_rankTerm_mono w).map_max.symm
  | imp p q ihp ihq =>
    simp only [sub, ev, ihp, ihq]
    exact (ev_rankTerm_gi w _ _).symm

private def rankValuation (n k : ℕ) : C n :=
  ⟨min (k + 1) (n + 1), by omega⟩

private lemma ev_rankFormula_val (n k : ℕ) (hk : k ≤ n) :
    (ev (rankValuation n) (rankFormula k)).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (by omega)
    have hval : (rankValuation n k).val = k + 1 := min_eq_left (by omega)
    have hlt : ev (rankValuation n) (rankFormula k) < rankValuation n k :=
      Fin.lt_def.mpr (by rw [hprev, hval]; omega)
    rw [ev_rankFormula_succ, if_pos hlt, hval]

private lemma ev_rankTerm_id {n : ℕ} (i : C n) :
    ev (rankValuation n) (rankTerm i) = i := by
  by_cases hi : i = ⊤
  · rw [hi, ev_rankTerm_top]
  have hlt := Fin.lt_def.mp (lt_top_iff_ne_top.mpr hi)
  rw [Fin.val_top] at hlt
  rw [rankTerm, if_neg hi]
  exact Fin.ext (ev_rankFormula_val n i.val (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_486570.main := by
  intro Γ a admissible n v premises
  let s : ℕ → F := fun x => rankTerm (v x)
  have conclusion : Valid (sub s a) := admissible s (by
    intro p hp m w
    change ev w (sub (fun x => rankTerm (v x)) p) = ⊤
    rw [ev_sub_rankTerm, premises p hp, ev_rankTerm_top])
  have h := conclusion n (rankValuation n)
  change ev (rankValuation n) (sub (fun x => rankTerm (v x)) a) = ⊤ at h
  simpa only [ev_sub_rankTerm, ev_rankTerm_id] using h
