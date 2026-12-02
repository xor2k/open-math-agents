import OMAStatements.S_arxiv_1803_06728

open OMA.S_arxiv_1803_06728

private theorem dir_flip (a b : ℤ) : hdir (a + hdir b) = -hdir a := by
  unfold hdir
  split_ifs <;> omega

private theorem dir_abs (a : ℤ) : |hdir a| = 1 := by
  unfold hdir
  split_ifs <;> norm_num

private theorem successors_ne (p : ℤ × ℤ) : hstep p ≠ vstep p := by
  intro h
  have hx := congrArg Prod.fst h
  change p.1 + hdir p.2 = p.1 at hx
  have hunit := dir_abs p.2
  rw [show hdir p.2 = 0 by omega, abs_zero] at hunit
  omega

private def diagonal (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + hdir p.2, p.2 + vdir p.1)

/-- The horizontal and vertical successors of a vertex share their other predecessor. -/
private theorem predecessors (p q : ℤ × ℤ) :
    (hstep q = hstep p ∨ vstep q = hstep p → q = p ∨ q = diagonal p) ∧
    (hstep q = vstep p ∨ vstep q = vstep p → q = p ∨ q = diagonal p) := by
  have hx : vdir (p.1 + hdir p.2) = -vdir p.1 := dir_flip _ _
  have hy : hdir (p.2 + vdir p.1) = -hdir p.2 := dir_flip _ _
  constructor
  · rintro (h | h)
    · left
      have hyq := congrArg Prod.snd h
      change q.2 = p.2 at hyq
      have hxq := congrArg Prod.fst h
      change q.1 + hdir q.2 = p.1 + hdir p.2 at hxq
      rw [hyq] at hxq
      exact Prod.ext (by omega) hyq
    · right
      have hxq := congrArg Prod.fst h
      change q.1 = p.1 + hdir p.2 at hxq
      have hyq := congrArg Prod.snd h
      change q.2 + vdir q.1 = p.2 at hyq
      rw [hxq, hx] at hyq
      exact Prod.ext hxq (by change q.2 = p.2 + vdir p.1; omega)
  · rintro (h | h)
    · right
      have hyq := congrArg Prod.snd h
      change q.2 = p.2 + vdir p.1 at hyq
      have hxq := congrArg Prod.fst h
      change q.1 + hdir q.2 = p.1 at hxq
      rw [hyq, hy] at hxq
      exact Prod.ext (by change q.1 = p.1 + hdir p.2; omega) hyq
    · left
      have hxq := congrArg Prod.fst h
      change q.1 = p.1 at hxq
      have hyq := congrArg Prod.snd h
      change q.2 + vdir q.1 = p.2 + vdir p.1 at hyq
      rw [hxq] at hyq
      exact Prod.ext hxq (by omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω steps injective_path horizontal vertical
  obtain ⟨i, hi, h_i⟩ := horizontal
  obtain ⟨j, hj, h_j⟩ := vertical
  have start : hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0 := by
    by_contra! hstart
    cases i with
    | zero => exact hstart.1 h_i.symm
    | succ i =>
      cases j with
      | zero => exact hstart.2 h_j.symm
      | succ j =>
        have hs_i := steps i (by omega)
        have hs_j := steps j (by omega)
        rw [h_i] at hs_i
        rw [h_j] at hs_j
        have earlier_ne (k : ℕ) (hk : k < n) : ω k ≠ ω n := by
          intro h
          exact (ne_of_lt hk) (injective_path k hk.le n le_rfl h)
        have hprev_i : ω i = diagonal (ω n) :=
          ((predecessors (ω n) (ω i)).1 (hs_i.imp Eq.symm Eq.symm)).resolve_left
            (earlier_ne i (by omega))
        have hprev_j : ω j = diagonal (ω n) :=
          ((predecessors (ω n) (ω j)).2 (hs_j.imp Eq.symm Eq.symm)).resolve_left
            (earlier_ne j (by omega))
        have hij := injective_path i (by omega) j (by omega) (hprev_i.trans hprev_j.symm)
        apply successors_ne (ω n)
        rw [← h_i, ← h_j, hij]
  refine ⟨start, ?_⟩
  rcases start with h | h <;> rw [← h]
  · change |(ω n).1 - ((ω n).1 + hdir (ω n).2)| + |(ω n).2 - (ω n).2| = 1
    rw [sub_add_cancel_left, abs_neg, dir_abs, sub_self, abs_zero, add_zero]
  · change |(ω n).1 - (ω n).1| + |(ω n).2 - ((ω n).2 + vdir (ω n).1)| = 1
    rw [sub_self, abs_zero, zero_add, sub_add_cancel_left, abs_neg]
    exact dir_abs (ω n).1
