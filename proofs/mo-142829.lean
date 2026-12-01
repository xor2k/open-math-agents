import OMAStatements.S_mo_142829

open OMA.S_mo_142829

theorem OMA.solution : type_of% @OMA.S_mo_142829.main := by
  intro n hn b
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    funext v
    rcases v with ⟨side, t⟩ | ⟨i, t⟩
    · rcases hs with rfl | rfl <;> cases side <;> norm_num [A, u]
    · cases b <;> simp [A, u]
  · intro r x hr hx he
    have hr0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr
    have hr_sq : 1 < r ^ 2 := by
      rw [← sq_abs r]
      nlinarith [sq_nonneg (|r| - 1)]
    -- On each pair, the adjacency operator is zero or an involution.
    have hpair (i : Fin n) (t : Bool) : x (.inr (i, t)) = 0 := by
      have he_pair (t : Bool) :
          (if b then x (.inr (i, !t)) else 0) = r * x (.inr (i, t)) :=
        congr_fun he (.inr (i, t))
      cases b
      · have ht : 0 = r * x (.inr (i, t)) := by simpa using he_pair t
        exact (mul_eq_zero.mp ht.symm).resolve_left hr0
      · have ht : x (.inr (i, !t)) = r * x (.inr (i, t)) := by
          simpa using he_pair t
        have hflip : x (.inr (i, t)) = r * x (.inr (i, !t)) := by
          simpa using he_pair (!t)
        have hprod : (r ^ 2 - 1) * x (.inr (i, t)) = 0 := by
          linear_combination -r * ht - hflip
        exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hr_sq.ne')
    -- The two vertices on each side of the four-cycle have the same neighbors.
    let y (side t : Bool) : ℝ := x (.inl (side, t))
    have he_cycle (side t : Bool) :
        y (!side) false + y (!side) true = r * y side t :=
      congr_fun he (.inl (side, t))
    have hside (side t : Bool) : y side t = y side false :=
      mul_left_cancel₀ hr0 ((he_cycle side t).symm.trans (he_cycle side false))
    have hfalse : 2 * y true false = r * y false false := by
      simpa only [Bool.not_false, hside, ← two_mul] using he_cycle false false
    have htrue : 2 * y false false = r * y true false := by
      simpa only [Bool.not_true, hside, ← two_mul] using he_cycle true false
    have ha : y false false ≠ 0 := by
      intro ha
      have hd : y true false = 0 := by
        rw [ha, mul_zero] at hfalse
        linarith only [hfalse]
      apply hx
      funext v
      rcases v with ⟨side, t⟩ | ⟨i, t⟩
      · change y side t = 0
        rw [hside side t]
        cases side
        · exact ha
        · exact hd
      · exact hpair i t
    have hprod : (r ^ 2 - 4) * y false false = 0 := by
      linear_combination -r * hfalse - 2 * htrue
    have hroot := (mul_eq_zero.mp hprod).resolve_right ha
    have hfactor : (r - 2) * (r + 2) = 0 := by
      linear_combination hroot
    have hs : r / 2 = 1 ∨ r / 2 = -1 := by
      rcases mul_eq_zero.mp hfactor with h | h
      · left
        linarith
      · right
        linarith
    refine ⟨r / 2, hs, by ring, y false false, ?_⟩
    funext v
    rcases v with ⟨side, t⟩ | ⟨i, t⟩
    · change y side t = y false false * u n (r / 2) (.inl (side, t))
      rw [hside side t]
      cases side
      · simp [u]
      · simp only [u]
        linear_combination hfalse / 2
    · simpa [u] using hpair i t
  · -- A unit vector at one endpoint has deviation of magnitude one half at its partner.
    let source : V n := .inr (⟨0, hn⟩, false)
    let target : V n := .inr (⟨0, hn⟩, true)
    let x (v : V n) : ℝ := if v = source then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.sum_eq_single source]
      · simp [x]
      · intro v _ hv
        simp [x, hv]
      · simp
    · let deviation (v : V n) := A n b x v - (A n false x v + A n true x v) / 2
      calc
        (1 / 4 : ℝ) = (deviation target) ^ 2 := by
          cases b <;> norm_num [deviation, A, x, source, target]
        _ ≤ ∑ v, (deviation v) ^ 2 :=
          Finset.single_le_sum (fun v _ => sq_nonneg (deviation v)) (Finset.mem_univ target)
