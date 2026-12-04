import OMAStatements.S_mo_335396

open OMA.S_mo_335396

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  classical
  intro n ε hε
  dsimp only
  have hD (ξ : Fin n → ℝ) (h : Fin n → Fin n → ℝ) (i j : Fin n) :
      (∑ k, ε k * (ξ k ^ 2 * h i j + ξ i * ξ j * h k k -
        ξ i * ξ k * h k j - ξ j * ξ k * h k i)) +
        ξ i * (∑ k, ε k * (ξ k * h k j - (1 / 2 : ℝ) * ξ j * h k k)) +
        ξ j * (∑ k, ε k * (ξ k * h k i - (1 / 2 : ℝ) * ξ i * h k k)) =
        (∑ k, ε k * ξ k ^ 2) * h i j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  refine ⟨hD, ?_, ?_⟩
  · simp only [hD]
    constructor
    · intro hpos i
      rcases hε i with hi | hi
      · exact hi
      · let ξ : Fin n → ℝ := fun k => if k = i then 1 else 0
        let h : Fin n → Fin n → ℝ := fun k l => if k = i ∧ l = i then 1 else 0
        have hξ : ξ ≠ 0 := by
          intro he
          have hh := congrFun he i
          norm_num [ξ] at hh
        have hn : h ≠ 0 := by
          intro he
          have hh := congrFun (congrFun he i) i
          norm_num [h] at hh
        have hs : ∀ k l, h k l = h l k := by
          intro k l
          simp [h, and_comm]
        have hq : (∑ k, ε k * ξ k ^ 2) = -1 := by
          calc
            _ = ∑ k : Fin n, if k = i then ε i else 0 := by
              apply Finset.sum_congr rfl
              intro k hk
              by_cases e : k = i
              · subst k
                simp [ξ]
              · simp [ξ, e]
            _ = -1 := by simp [hi]
        have hh := hpos ξ hξ h hs hn
        rw [hq] at hh
        have hnon : (∑ k, ∑ l, h k l * (-1 * h k l)) ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          apply Finset.sum_nonpos
          intro l hl
          nlinarith [sq_nonneg (h k l)]
        exact (not_lt_of_ge hnon hh).elim
    · intro he ξ hξ h hs hn
      obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ 0 := by
        by_contra! ha
        apply hξ
        funext k
        exact ha k
      have hq : 0 < ∑ k, ε k * ξ k ^ 2 := by
        simp only [he, one_mul]
        exact Finset.sum_pos' (fun l _ => sq_nonneg (ξ l))
          ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
      let q : ℝ := ∑ k, ε k * ξ k ^ 2
      change 0 < ∑ i, ∑ j, h i j * (q * h i j)
      change 0 < q at hq
      have hterm : ∀ i j, h i j * (q * h i j) = q * h i j ^ 2 := by
        intro i j
        ring
      simp only [hterm]
      obtain ⟨i, j, hij⟩ : ∃ i j, h i j ≠ 0 := by
        by_contra! hz
        apply hn
        funext i j
        exact hz i j
      refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg hq.le (sq_nonneg (h k l))) ⟨i, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun l _ => mul_nonneg hq.le (sq_nonneg (h i l)))
        ⟨j, Finset.mem_univ _, mul_pos hq (sq_pos_of_ne_zero hij)⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      intro he
      subst j
      rw [hi] at hj
      norm_num at hj
    let ξ : Fin n → ℝ := fun k => if k = i then 1 else if k = j then 1 else 0
    refine ⟨ξ, ?_, ?_⟩
    · intro he
      have hh := congrFun he i
      norm_num [ξ] at hh
    · calc
        _ = ∑ k : Fin n, ((if k = i then ε i else 0) + (if k = j then ε j else 0)) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases hki : k = i
          · subst k
            simp [ξ, hij]
          · by_cases hkj : k = j
            · subst k
              simp [ξ, hki]
            · simp [ξ, hki, hkj]
        _ = 0 := by
          simp [Finset.sum_add_distrib, hi, hj]
