import OMAStatements.S_mo_50553

theorem OMA.solution : type_of% @OMA.S_mo_50553.main := by
  intro e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [OMA.S_mo_50553.kahlerCone, OMA.S_mo_50553.intPair,
      OMA.S_mo_50553.fiberClass, OMA.S_mo_50553.negCurve, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · rintro ⟨a, b⟩ ⟨ha, hab⟩
    simp only [OMA.S_mo_50553.selfInt, OMA.S_mo_50553.intPair]
    have hpos : 0 < 2 * b - (e : ℝ) * a := by
      have he : (0 : ℝ) ≤ (e : ℝ) * a := mul_nonneg (Nat.cast_nonneg e) ha.le
      linarith
    have heq : -(e : ℝ) * a * a + a * b + b * a = a * (2 * b - (e : ℝ) * a) := by ring
    rw [heq]
    exact mul_pos ha hpos
  · rintro ⟨a, b⟩ ⟨ha, hab⟩ p q hp hq hpq
    simp only [OMA.S_mo_50553.intPair]
    have heq : -(e : ℝ) * a * p + a * q + b * p = (b - (e : ℝ) * a) * p + a * q := by ring
    rw [heq]
    have hdiff : 0 < b - (e : ℝ) * a := sub_pos.mpr hab
    rcases hpq with hp0 | hq0
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hp_pos) (mul_nonneg ha.le hq)
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hdiff.le hp) (mul_pos ha hq_pos)
  · rintro ⟨a1, b1⟩ ⟨ha1, hab1⟩ ⟨a2, b2⟩ ⟨ha2, hab2⟩ t ht0 ht1
    simp only [OMA.S_mo_50553.kahlerCone, Set.mem_ofPred_eq] at ha1 hab1 ha2 hab2 ⊢
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    by_cases ht : t = 0
    · subst ht; constructor <;> linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      constructor <;> nlinarith
  · rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨hna, _⟩
    linarith
  · constructor
    · simp [OMA.S_mo_50553.kahlerCone, OMA.S_mo_50553.fiberClass]
    · simp [OMA.S_mo_50553.kahlerCone]
  · simp only [OMA.S_mo_50553.kahlerCone, OMA.S_mo_50553.c1Class, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h2⟩
      have hcast : (e : ℝ) < 2 := by linarith
      have hnat : e < 2 := by exact_mod_cast hcast
      omega
    · rintro (rfl | rfl) <;> norm_num
