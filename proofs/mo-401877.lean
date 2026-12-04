import OMAStatements.S_mo_401877

open OMA.S_mo_401877

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h₀ hscale
  constructor
  · intro ha
    have hb : 0 < -2 * a := by linarith
    have hden (t : ℝ) (ht : 0 ≤ t) : 0 < 1 - 2 * a * t := by
      nlinarith [mul_nonneg hb.le ht]
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨K * (1 - 2 * a * 1), fun x => ?_⟩
      apply (div_le_iff₀ (hden 1 zero_le_one)).mp
      simpa only [one_mul, hscale x 1 zero_le_one] using hK x 1 zero_le_one
    · rintro ⟨C, hC⟩
      refine ⟨C / (-2 * a), fun x t ht => ?_⟩
      have hratio : t / (1 - 2 * a * t) ≤ 1 / (-2 * a) := by
        apply (div_le_div_iff₀ (hden t ht) hb).2
        nlinarith
      calc
        t * R x t = R x 0 * (t / (1 - 2 * a * t)) := by
          rw [hscale x t ht]
          ring
        _ ≤ R x 0 * (1 / (-2 * a)) :=
          mul_le_mul_of_nonneg_left hratio (h₀ x)
        _ = R x 0 / (-2 * a) := by ring
        _ ≤ C / (-2 * a) := div_le_div_of_nonneg_right (hC x) hb.le
  · intro ha
    subst a
    have hflat (x : X) (t : ℝ) (ht : 0 ≤ t) : R x t = R x 0 := by
      simpa using hscale x t ht
    constructor
    · intro h
      obtain ⟨x, t, ht, hxt⟩ := h 0
      refine ⟨x, ?_⟩
      rw [hflat x t ht] at hxt
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hn))) hxt
    · rintro ⟨x, hx⟩ K
      have ht : 0 ≤ (max K 0 + 1) / R x 0 :=
        div_nonneg (by linarith [le_max_right K 0]) hx.le
      refine ⟨x, (max K 0 + 1) / R x 0, ht, ?_⟩
      rw [hflat x _ ht, div_mul_cancel₀ _ (ne_of_gt hx)]
      linarith [le_max_left K 0]
