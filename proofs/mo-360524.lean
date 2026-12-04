import OMAStatements.S_mo_360524
open OMA.S_mo_360524

private theorem mo360524_gap (x y : ℝ) (a b : ℚ) :
    x * y - opt x y a b = (x - (a : ℝ)) * (y - (b : ℝ)) := by
  simp only [opt, Rat.smul_def, Rat.cast_mul]
  ring

private theorem mo360524_lower_lt {x y t : ℝ} (h : lower x y t) : t < x * y := by
  obtain ⟨a, b, hab, rfl⟩ := h
  apply sub_pos.mp
  rw [mo360524_gap]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)

private theorem mo360524_lt_upper {x y t : ℝ} (h : upper x y t) : x * y < t := by
  obtain ⟨a, b, hab, rfl⟩ := h
  apply sub_neg.mp
  rw [mo360524_gap]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hb)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)

private theorem mo360524_lower_near {x y r : ℝ} (h : r < x * y) :
    ∃ t, lower x y t ∧ r < t := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_rat_btwn (show x - 1 < x by linarith)
  obtain ⟨b, hb₀, hb₁⟩ := exists_rat_btwn (show y - (x * y - r) < y by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha₁, hb₁⟩, rfl⟩, ?_⟩
  have hgap : (x - (a : ℝ)) * (y - (b : ℝ)) < 1 * (y - (b : ℝ)) :=
    mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hb₁)
  rw [← mo360524_gap, one_mul] at hgap
  linarith

private theorem mo360524_upper_near {x y r : ℝ} (h : x * y < r) :
    ∃ t, upper x y t ∧ t < r := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_rat_btwn (show x - 1 < x by linarith)
  obtain ⟨b, hb₀, hb₁⟩ := exists_rat_btwn (show y < y + (r - x * y) by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha₁, hb₀⟩, rfl⟩, ?_⟩
  have hgap : (x - (a : ℝ)) * ((b : ℝ) - y) < 1 * ((b : ℝ) - y) :=
    mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hb₀)
  have heq : opt x y a b - x * y = (x - (a : ℝ)) * ((b : ℝ) - y) := by
    calc
      opt x y a b - x * y = -(x * y - opt x y a b) := by ring
      _ = (x - (a : ℝ)) * ((b : ℝ) - y) := by rw [mo360524_gap]; ring
  rw [← heq, one_mul] at hgap
  linarith

private theorem mo360524_mul (x y : ℝ) : conwayMul x y = x * y := by
  unfold conwayMul
  have hle : ∀ t ∈ {t | lower x y t}, t ≤ x * y :=
    fun _ ht => (mo360524_lower_lt ht).le
  have hbdd : BddAbove {t | lower x y t} := ⟨x * y, hle⟩
  obtain ⟨t, ht, _⟩ := mo360524_lower_near (x := x) (y := y)
    (show x * y - 1 < x * y by linarith)
  apply le_antisymm (csSup_le ⟨t, ht⟩ hle)
  by_contra! h
  obtain ⟨u, hu, hsu⟩ := mo360524_lower_near h
  exact (not_lt_of_ge (le_csSup hbdd hu)) hsu

private theorem mo360524_rep (x y : ℝ) : Represents x y (x * y) := by
  intro q
  constructor
  · exact ⟨mo360524_lower_near, fun ⟨t, ht, hqt⟩ => hqt.trans (mo360524_lower_lt ht)⟩
  · exact ⟨mo360524_upper_near, fun ⟨t, ht, htq⟩ => (mo360524_lt_upper ht).trans htq⟩

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [mo360524_mul]
    exact mo360524_rep x y
  · intro x y z
    rw [mo360524_mul]
    constructor
    · intro hz
      have hq (q : ℚ) : ((q : ℝ) < z) ↔ (q : ℝ) < x * y :=
        (hz q).1.trans (mo360524_rep x y q).1.symm
      apply le_antisymm
      · by_contra! h
        obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
        exact (not_lt_of_ge h₁.le) ((hq q).mp h₂)
      · by_contra! h
        obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
        exact (not_lt_of_ge h₁.le) ((hq q).mpr h₂)
    · rintro rfl
      exact mo360524_rep x y
  · intro x y z
    simp only [mo360524_mul, mul_assoc]
