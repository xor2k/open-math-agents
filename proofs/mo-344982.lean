import OMAStatements.S_mo_344982

open OMA.S_mo_344982

private lemma mo344982_mass_pos {s k : ℕ} (x : Fin s → Fin k) (i : Fin s) :
    0 < mass x (x i) := by
  have hm : i ∈ (Finset.univ.filter fun j => x j = x i) := by simp
  unfold mass
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨i, hm⟩)
    (by exact_mod_cast (show 0 < s from Nat.zero_lt_of_lt i.isLt))

private lemma mo344982_bound {s a : ℕ} (hs : 0 < s) (x : Fin s → Fin a)
    (y : Fin s → Fin 2) (hy : fair y) : information x y ≤ Real.log 2 := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  unfold information
  apply (div_le_iff₀ hsr).2
  calc
    _ ≤ ∑ _i : Fin s, Real.log 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := mo344982_mass_pos x i
      have hj : i ∈ (Finset.univ.filter fun j => x j = x i ∧ y j = y i) := by simp
      have hp : (0 : ℚ) <
          ((Finset.univ.filter fun j => x j = x i ∧ y j = y i).card : ℚ) / s :=
        div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨i, hj⟩) hsq
      have hc : (Finset.univ.filter fun j => x j = x i ∧ y j = y i).card ≤
          (Finset.univ.filter fun j => x j = x i).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      have hle : likelihoodRatio x y i ≤ (2 : ℚ) := by
        unfold likelihoodRatio
        rw [hy (y i), div_le_iff₀ (mul_pos hm (by norm_num))]
        ring_nf
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hsq.le
      have hpos : 0 < likelihoodRatio x y i := by
        unfold likelihoodRatio
        rw [hy (y i)]
        exact div_pos hp (mul_pos hm (by norm_num))
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    _ = _ := by simp [mul_comm]

private lemma mo344982_info {s a b : ℕ} (hs : 0 < s)
    (x : Fin s → Fin a) (y : Fin s → Fin b) (r : ℚ)
    (h : ∀ i, likelihoodRatio x y i = r) :
    information x y = Real.log (r : ℝ) := by
  have hn : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold information
  simp [h, hn]

private lemma mo344982_zero {k : ℕ} (p q : Fin k → ℚ) (h : ∀ i, p i = q i)
    (hp : ∀ i, 0 ≤ p i) : Wasserstein p q 0 := by
  classical
  let w : Fin k → Fin k → ℝ := fun i j => if i = j then p i else 0
  refine ⟨⟨w, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    dsimp [w]
    split_ifs
    · exact_mod_cast hp i
    · exact le_rfl
  · intro i
    simp [w]
  · intro j
    simp [w, h, Finset.sum_ite_eq']
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hij : i = j
    · subst j
      simp
    · simp [w, hij]
  · rintro c ⟨v, hv, rfl⟩
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hv.1 i j) (abs_nonneg _)

private lemma mo344982_lower {k : ℕ} {p q : Fin k → ℚ} {w : Fin k → Fin k → ℝ}
    (hw : IsPlan p q w) :
    (∑ i : Fin k, (p i : ℝ) * i.val) - (∑ j : Fin k, (q j : ℝ) * j.val) ≤ cost w := by
  have hr : (∑ i : Fin k, (p i : ℝ) * i.val) =
      ∑ i : Fin k, ∑ j : Fin k, w i j * i.val := by
    simp only [← hw.2.1, Finset.sum_mul]
  have hc : (∑ j : Fin k, (q j : ℝ) * j.val) =
      ∑ i : Fin k, ∑ j : Fin k, w i j * j.val := by
    rw [Finset.sum_comm]
    simp only [← hw.2.2, Finset.sum_mul]
  rw [hr, hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw.1 i j)

private def mo344982_x : Fin 16 → Fin 8 :=
  ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]

private def mo344982_y : Fin 16 → Fin 8 :=
  ![0, 4, 2, 6, 1, 5, 3, 7, 4, 0, 6, 2, 5, 1, 7, 3]

private def mo344982_u : Fin 4 → Fin 3 := ![1, 1, 2, 2]

private def mo344982_v : Fin 4 → Fin 3 := ![1, 2, 1, 2]

private def mo344982_z : Fin 4 → Fin 3 := ![0, 0, 1, 1]

private lemma mo344982_u_mass (i : Fin 3) : mass mo344982_u i = ![(0 : ℚ), 1/2, 1/2] i := by
  revert i
  decide +kernel

private lemma mo344982_z_mass (i : Fin 3) : mass mo344982_z i = ![(1/2 : ℚ), 1/2, 0] i := by
  revert i
  decide +kernel

private lemma mo344982_one : Wasserstein (mass mo344982_u) (mass mo344982_z) 1 := by
  let w₀ (i j : Fin 3) : ℝ :=
    if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then 1 / 2 else 0
  refine ⟨⟨w₀, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    unfold w₀
    split_ifs <;> norm_num
  · intro i
    fin_cases i <;>
      norm_num [Fin.sum_univ_succ, w₀, mo344982_u_mass]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_succ, w₀, mo344982_z_mass]
  · norm_num [cost, Fin.sum_univ_succ, w₀]
  · rintro c ⟨w, hw, rfl⟩
    have hl := mo344982_lower hw
    norm_num [Fin.sum_univ_succ, mo344982_u_mass, mo344982_z_mass] at hl
    exact hl

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_344982.main := by
  refine ⟨mo344982_bound, ?_, ?_, ?_⟩
  · decide +kernel
  · have hm : ∀ j, mass mo344982_x j = 1/8 ∧ mass mo344982_y j = 1/8 := by decide +kernel
    refine ⟨mo344982_x, mo344982_y, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fair
      decide +kernel
    · unfold fair
      decide +kernel
    · simpa using mo344982_info (by decide +kernel) mo344982_x (bit ∘ mo344982_y) 2 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) mo344982_y (bit ∘ mo344982_x) 2 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) mo344982_x (bit ∘ mo344982_x) 2 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) mo344982_x mo344982_y 4 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) mo344982_x mo344982_x 8 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) (bit ∘ mo344982_x) (bit ∘ mo344982_y) 1 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) (bit ∘ mo344982_x) (bit ∘ mo344982_x) 2 (by decide +kernel)
    · exact mo344982_zero _ _ (fun j => (hm j).1.trans (hm j).2.symm)
        (fun j => by rw [(hm j).1]; norm_num)
    · norm_num [mean, Fin.sum_univ_succ, Function.comp_def, bit, mo344982_x, mo344982_y]
  · refine ⟨mo344982_u, mo344982_v, mo344982_z, ?_, ?_, ?_, mo344982_one, ?_, ?_⟩
    · simpa using mo344982_info (by decide +kernel) mo344982_u mo344982_v 1 (by decide +kernel)
    · simpa using mo344982_info (by decide +kernel) mo344982_u mo344982_z 2 (by decide +kernel)
    · exact mo344982_zero _ _ (by decide +kernel) (by decide +kernel)
    · norm_num [mean, Fin.sum_univ_succ, mo344982_u, mo344982_v]
    · norm_num [mean, Fin.sum_univ_succ, mo344982_u, mo344982_z]
