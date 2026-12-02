import OMAStatements.S_arxiv_2302_05791

open OMA.S_arxiv_2302_05791

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 hm1 hm2 hm3 hm4 hm5 h135 h24 hv
  have hd : 0 < m4 - m5 := by linarith
  let rate (a b : ℝ) : ℝ := (b - m4 * a) / (m4 - m5)
  have rate_mul (a b : ℝ) : rate a b * (m4 - m5) = b - m4 * a :=
    div_mul_cancel₀ _ (ne_of_gt hd)
  -- The third equation gives (m4 - m5) * t = b - m4 * a for the common rate t.
  have hcoeff : m4 * (m1 + m3) - m2 * m5 = m4 - m5 := by
    linear_combination m4 * h135 - m5 * h24
  have third (a b t : ℝ) :
      m4 * ((b - m3 * t) - (a + m1 * t)) - m2 * (-m5 * t - b) =
        b - m4 * a - t * (m4 - m5) := by
    linear_combination b * h24 - t * hcoeff
  have clearThird (b x y z : ℝ) :
      (y - x) / m2 - (z - b) / m4 = 0 ↔
        m4 * (y - x) - m2 * (z - b) = 0 := by
    simp only [sub_eq_zero, div_eq_div_iff (ne_of_gt hm2) (ne_of_gt hm4), mul_comm]
  have formula (a b x y z : ℝ) :
      LinSys m1 m2 m3 m4 m5 a x y b z ↔
        x = a + m1 * rate a b ∧ y = b - m3 * rate a b ∧ z = -m5 * rate a b := by
    unfold LinSys
    rw [neg_mul]
    simp only [one_div_mul_eq_div]
    rw [clearThird]
    constructor
    · rintro ⟨eq1, eq2, eq3⟩
      let t := (b - y) / m3
      have hx : x = a + m1 * t := by
        have h : (x - a) / m1 = t := (sub_eq_zero.mp eq1).symm
        have h := (div_eq_iff (ne_of_gt hm1)).mp h
        linear_combination h
      have hy : y = b - m3 * t := by
        have h : (b - y) / m3 = t := rfl
        have h := (div_eq_iff (ne_of_gt hm3)).mp h
        linear_combination -h
      have hz : z = -m5 * t := by
        have h : z / m5 = -t := by
          change -(z / m5) - t = 0 at eq2
          linarith only [eq2]
        have h := (div_eq_iff (ne_of_gt hm5)).mp h
        linear_combination h
      rw [hx, hy, hz, third] at eq3
      have ht : t = rate a b :=
        (eq_div_iff (ne_of_gt hd)).mpr (sub_eq_zero.mp eq3).symm
      rw [ht] at hx hy hz
      exact ⟨hx, hy, hz⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · field_simp [ne_of_gt hm1, ne_of_gt hm3]
        ring
      · field_simp [ne_of_gt hm3, ne_of_gt hm5]
        ring
      · rw [third, rate_mul, sub_self]
  let lower : ℝ := m4 - (m4 - m5) / m1
  have lower_eq : m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = lower := by
    dsimp [lower]
    field_simp [ne_of_gt hm1, ne_of_gt hm5]
  have region (p : ℝ × ℝ) :
      p ∈ ThetaL m1 m4 m5 ↔
        p.1 < 0 ∧ p.2 < 0 ∧ p.2 < lower * p.1 ∧ m4 * p.1 < p.2 := by
    change (p.1 < 0 ∧ p.2 < 0 ∧ _ < p.2 / p.1 ∧ p.2 / p.1 < m4) ↔ _
    rw [lower_eq]
    constructor
    · rintro ⟨ha, hb, hlo, hhi⟩
      exact ⟨ha, hb, (lt_div_iff_of_neg ha).mp hlo, (div_lt_iff_of_neg ha).mp hhi⟩
    · rintro ⟨ha, hb, hlo, hhi⟩
      exact ⟨ha, hb, (lt_div_iff_of_neg ha).mpr hlo, (div_lt_iff_of_neg ha).mpr hhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    refine ⟨(a + m1 * rate a b, b - m3 * rate a b, -m5 * rate a b),
      (formula a b _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨x, y, z⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := (formula a b x y z).mp h
    rfl
  · have hlo : lower < m4 := sub_lt_self _ (div_pos hd hm1)
    have hmax : max 0 lower < m4 := max_lt_iff.mpr ⟨hm4, hlo⟩
    let r := (max 0 lower + m4) / 2
    have hr : max 0 lower < r := by
      dsimp [r]
      linarith
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hrl : lower < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hr4 : r < m4 := by
      dsimp [r]
      linarith
    refine ⟨(-1, -r), (region _).mpr ?_⟩
    dsimp
    exact ⟨by norm_num, neg_lt_zero.mpr hr0, by linarith, by linarith⟩
  · have hset : ThetaL m1 m4 m5 =
        {p | p.1 < 0} ∩ ({p | p.2 < 0} ∩
          ({p | p.2 < lower * p.1} ∩ {p | m4 * p.1 < p.2})) :=
      Set.ext region
    rw [hset]
    exact (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).inter
          (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)))
  · intro a b x y z hp hsys
    obtain ⟨_, hb, hlo, hhi⟩ := (region (a, b)).mp hp
    obtain ⟨hx, hy, hz⟩ := (formula a b x y z).mp hsys
    have ht : 0 < rate a b := div_pos (sub_pos.mpr hhi) hd
    have hx' : a + m1 * rate a b = (b - lower * a) * m1 / (m4 - m5) := by
      dsimp [rate, lower]
      field_simp [ne_of_gt hm1, ne_of_gt hd]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hx, hx']
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlo) hm1) hd
    · rw [hy]
      exact (sub_lt_self _ (mul_pos hm3 ht)).trans hb
    · rw [hz]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm5) ht
