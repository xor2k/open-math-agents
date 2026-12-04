import OMAStatements.S_mo_270184

open OMA.S_mo_270184

lemma OMA.mo270184_stable_vector {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    Stable (![ (1, 0), (0, 1), (x, 1)] : Triple K) := by
  constructor
  · intro i hi
    fin_cases i
    · have h := congrArg Prod.fst hi
      change (1 : K) = 0 at h
      exact one_ne_zero h
    · have h := congrArg Prod.snd hi
      change (1 : K) = 0 at h
      exact one_ne_zero h
    · have h := congrArg Prod.snd hi
      change (1 : K) = 0 at h
      exact one_ne_zero h
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (1 : K) * 1 - 0 * 0 ≠ 0
      simpa using (one_ne_zero : (1 : K) ≠ 0)
    · change (1 : K) * 1 - 0 * x ≠ 0
      simpa using (one_ne_zero : (1 : K) ≠ 0)
    · change (0 : K) * 0 - 1 * 1 ≠ 0
      simpa only [zero_mul, one_mul, zero_sub] using
        (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
    · exact (hij rfl).elim
    · change (0 : K) * 1 - 1 * x ≠ 0
      simpa only [zero_mul, one_mul, zero_sub] using (neg_ne_zero.mpr hx)
    · change x * 0 - 1 * 1 ≠ 0
      simpa only [mul_zero, one_mul, zero_sub] using
        (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
    · change x * 1 - 1 * 0 ≠ 0
      simpa only [mul_one, mul_zero, sub_zero] using hx
    · exact (hij rfl).elim

theorem OMA.solution : type_of% @OMA.S_mo_270184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, hpairs⟩ := hp
    let u := p 0
    let v := p 1
    let w := p 2
    let s := wedge u w
    let t := wedge w v
    have hs : s ≠ 0 := hpairs 0 2 (by decide)
    have ht : t ≠ 0 := hpairs 2 1 (by decide)
    have huv : wedge u v ≠ 0 := hpairs 0 1 (by decide)
    refine ⟨v.2 * s, -v.1 * s, -u.2 * t, u.1 * t, ?_, ?_⟩
    · have hdet :
          (v.2 * s) * (u.1 * t) - (-v.1 * s) * (-u.2 * t) =
            wedge u v * s * t := by
        unfold wedge
        ring
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero huv hs) ht
    · intro i
      fin_cases i
      · change ((v.2 * s) * u.1 + (-v.1 * s) * u.2) * 0 -
            ((-u.2 * t) * u.1 + (u.1 * t) * u.2) * 1 = 0
        ring
      · change ((v.2 * s) * v.1 + (-v.1 * s) * v.2) * 1 -
            ((-u.2 * t) * v.1 + (u.1 * t) * v.2) * 0 = 0
        ring
      · change ((v.2 * s) * w.1 + (-v.1 * s) * w.2) * 1 -
            ((-u.2 * t) * w.1 + (u.1 * t) * w.2) * 1 = 0
        dsimp [s, t, wedge]
        ring
  · simpa only [standard] using
      (OMA.mo270184_stable_vector (1 : ℂ) one_ne_zero)
  · simpa only [standard] using
      (OMA.mo270184_stable_vector (1 : ℝ) one_ne_zero)
  · simpa only [reversed] using
      (OMA.mo270184_stable_vector (-1 : ℝ) (by norm_num))
  · rintro ⟨a, b, c, d, hpos, hmaps⟩
    have h0 := hmaps 0
    have h1 := hmaps 1
    have h2 := hmaps 2
    change (a * 1 + b * 0) * 0 - (c * 1 + d * 0) * 1 = 0 at h0
    change (a * 0 + b * 1) * 1 - (c * 0 + d * 1) * 0 = 0 at h1
    change (a * 1 + b * 1) * 1 - (c * 1 + d * 1) * (-1) = 0 at h2
    have hc : c = 0 := by
      linear_combination -h0
    have hb : b = 0 := by
      linear_combination h1
    have ha : a = -d := by
      linear_combination h2 - hb - hc
    rw [ha, hb, hc] at hpos
    nlinarith only [hpos, mul_self_nonneg d]
