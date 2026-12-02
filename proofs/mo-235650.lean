import OMAStatements.S_mo_235650

open FiniteIsingUpdates

private theorem blend_le_blend {p a b c d : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : blend p a b ≤ blend p c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hbd hp.1)

private theorem blend_le_of_le {p a b c : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (ha : a ≤ c) (hb : b ≤ c) : blend p a b ≤ c := by
  calc
    blend p a b ≤ blend p c c := blend_le_blend hp ha hb
    _ = c := by unfold blend; ring

private theorem blend_zero (a b : ℝ) : blend 0 a b = a := by simp [blend]

private theorem blend_one (a b : ℝ) : blend 1 a b = b := by simp [blend]

private theorem actionValue_le_greedy {J h : ℝ} (hh : 0 ≤ h) (hhJ : h ≤ J)
    {q : Policy} (hq : admissible q) (s : State) (i : Bool) :
    actionValue q (score J h) s i ≤ actionValue greedy (score J h) s i := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> cases i <;>
    simp [actionValue, greedy, update, score, spin, blend_zero, blend_one] <;>
    exact blend_le_of_le (hq _ _) (by linarith) (by linarith)

private theorem step_mono (q : Policy) (hq : admissible q) {f g : State → ℝ}
    (hfg : ∀ s, f s ≤ g s) (s : State) : step q f s ≤ step q g s := by
  have ha (i : Bool) : actionValue q f s i ≤ actionValue q g s i :=
    blend_le_blend (hq s i) (hfg _) (hfg _)
  exact div_le_div_of_nonneg_right (add_le_add (ha false) (ha true)) (by norm_num)

private theorem finalValue_greedy (J h : ℝ) (q : Policy) :
    finalValue J h q greedy = J - 2 * h + h * (q initial false + q initial true) := by
  simp [finalValue, step, actionValue, greedy, initial, update, score, spin, blend]
  ring

private theorem finalValue_plus_plus (J h : ℝ) : finalValue J h plus plus = h := by
  simp [finalValue, step, actionValue, plus, initial, update, score, spin, blend]
  ring

private theorem finalValue_le_of_first_sum {J h b : ℝ} (hh : 0 ≤ h) (hhJ : h ≤ J)
    {q₁ q₂ : Policy} (hq₁ : admissible q₁) (hq₂ : admissible q₂)
    (hb : q₁ initial false + q₁ initial true ≤ b) :
    finalValue J h q₁ q₂ ≤ J - 2 * h + h * b := by
  have hlast (s : State) : step q₂ (score J h) s ≤ step greedy (score J h) s :=
    div_le_div_of_nonneg_right
      (add_le_add (actionValue_le_greedy hh hhJ hq₂ s false)
        (actionValue_le_greedy hh hhJ hq₂ s true)) (by norm_num)
  calc
    finalValue J h q₁ q₂ ≤ finalValue J h q₁ greedy := step_mono q₁ hq₁ hlast initial
    _ = J - 2 * h + h * (q₁ initial false + q₁ initial true) := finalValue_greedy J h q₁
    _ ≤ J - 2 * h + h * b := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb hh)

private theorem heatBath_admissible (J h : ℝ) (β : Policy) :
    admissible (firstHeatBath J h β) := by
  intro s i
  have hp := Real.exp_pos (β s i * score J h (update s i true))
  have hm := Real.exp_pos (β s i * score J h (update s i false))
  exact ⟨div_nonneg hp.le (add_pos hp hm).le,
    (div_le_one (add_pos hp hm)).mpr (le_add_of_nonneg_right hm.le)⟩

private theorem heatBath_initial_le_half {J h : ℝ} (hhJ : h ≤ J) (β : Policy)
    (hβ : ∀ s i, 0 ≤ β s i) (i : Bool) : firstHeatBath J h β initial i ≤ 1 / 2 := by
  have hs : score J h (update initial i true) ≤ score J h (update initial i false) := by
    cases i <;> simp [initial, update, score, spin] <;> linarith
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (hβ initial i))
  unfold firstHeatBath
  rw [div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  linarith

private theorem finalValue_heatBath_le {J h : ℝ} (hh : 0 ≤ h) (hhJ : h ≤ J) (β : Policy)
    (hβ : ∀ s i, 0 ≤ β s i) (q₂ : Policy) (hq₂ : admissible q₂) :
    finalValue J h (firstHeatBath J h β) q₂ ≤ J - h := by
  calc
    finalValue J h (firstHeatBath J h β) q₂ ≤ J - 2 * h + h * 1 :=
      finalValue_le_of_first_sum hh hhJ (heatBath_admissible J h β) hq₂
        (by linarith [heatBath_initial_le_half hhJ β hβ false,
          heatBath_initial_le_half hhJ β hβ true])
    _ = J - h := by ring

private theorem guide_eq :
    firstHeatBath 0 1 (constantPolicy (Real.log 7 / 2)) = constantPolicy (7 / 8) := by
  funext s i
  have hs : score 0 1 (update s i true) - score 0 1 (update s i false) = 2 := by
    rcases s with ⟨a, b⟩
    cases i <;> simp [score, update, spin] <;> ring
  let low := (Real.log 7 / 2) * score 0 1 (update s i false)
  let high := (Real.log 7 / 2) * score 0 1 (update s i true)
  have hd : high - low = Real.log 7 := by
    dsimp [high, low]
    rw [← mul_sub, hs]
    ring
  have he : Real.exp high = 7 * Real.exp low := by
    calc
      Real.exp high = Real.exp (Real.log 7 + low) := by rw [← hd, sub_add_cancel]
      _ = 7 * Real.exp low := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  change Real.exp high / (Real.exp high + Real.exp low) = 7 / 8
  rw [div_eq_iff (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne', he]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_235650.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J h hh hhJ
    constructor
    · intro q₁ q₂ hq₁ hq₂
      calc
        finalValue J h q₁ q₂ ≤ J - 2 * h + h * 2 :=
          finalValue_le_of_first_sum hh hhJ hq₁ hq₂
            (by linarith [(hq₁ initial false).2, (hq₁ initial true).2])
        _ = J := by ring
    · rw [finalValue_greedy]
      unfold plus
      ring
  · exact fun J h hh hhJ => finalValue_heatBath_le (J := J) (h := h) hh hhJ
  · intro J h hJh hhJ β hβ q₂ hq₂
    rw [finalValue_plus_plus]
    exact (finalValue_heatBath_le (by linarith) hhJ β hβ q₂ hq₂).trans_lt (by linarith)
  · dsimp only
    constructor
    · rw [guide_eq]
      norm_num [finalValue, step, actionValue, constantPolicy, initial, update, score, spin, blend]
    · intro β hβ q₂ hq₂
      have h := finalValue_heatBath_le (J := 1) (h := 3 / 4)
        (by norm_num) (by norm_num) β hβ q₂ hq₂
      norm_num at h ⊢
      exact h
