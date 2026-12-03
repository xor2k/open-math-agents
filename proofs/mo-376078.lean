import OMAStatements.S_mo_376078

open OMA.S_mo_376078
open Filter

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  constructor
  · intro η ε hη hη1 hε hε1
    obtain ⟨α, hα⟩ := exists_nat_gt ((2 : ℝ) / η)
    let d : ℝ := η ^ (2 * α)
    let f : ℕ → ℝ := fun k => if k = α then d else 0
    have hd : 0 < d := pow_pos hη _
    have hanti : StrictAnti (fun n : ℕ => η ^ n) := by
      intro m n hmn
      exact pow_lt_pow_right_of_lt_one₀ hη hη1 hmn
    have hdlo : η ^ (2 * α + 2) < d :=
      hanti (show 2 * α < 2 * α + 2 by omega)
    have hlog : Real.log η ≤ 0 := by
      linarith only [Real.log_le_sub_one_of_pos hη, hη1]
    have hαη : (2 : ℝ) < (α : ℝ) * η := (div_lt_iff₀ hη).mp hα
    have htail : d ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η)) := by
      have he : 4 + 2 * (α : ℝ) * (1 - η) ≤ 2 * (α : ℝ) := by
        linarith only [hαη]
      change η ^ (2 * α) ≤ _
      rw [← Real.rpow_natCast η (2 * α)]
      simp only [Real.rpow_def_of_pos hη]
      apply Real.exp_le_exp.mpr
      push_cast
      exact mul_le_mul_of_nonpos_left he hlog
    refine ⟨d, α, f, 0, hd, hdlo, le_rfl, ?_, ?_, ?_, ?_⟩
    · have hEventually : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] f := by
        apply Filter.eventually_atTop.2
        refine ⟨α + 1, fun k hk => ?_⟩
        have hne : k ≠ α := by omega
        simp [f, hne]
      exact Filter.Tendsto.congr' hEventually tendsto_const_nhds
    · intro k
      by_cases hk : k = α
      · subst k
        simpa only [f, if_pos (rfl : α = α), zero_sub, abs_neg, abs_of_pos hd]
          using htail
      · simpa only [f, if_neg hk, sub_zero, abs_zero] using
          (Real.rpow_pos_of_pos hη (4 + 2 * (k : ℝ) * (1 - η))).le
    · intro k hklo hkhi
      have hk : k = α := by
        rcases lt_trichotomy k α with h | h | h
        · have hm : 2 * k + 2 ≤ 2 * α := by omega
          exact (not_lt_of_ge (hanti.antitone hm) hklo).elim
        · exact h
        · have hm : 2 * α < 2 * k := by omega
          exact (not_lt_of_ge hkhi (hanti hm)).elim
      subst k
      have hf : f α = d := by simp [f]
      rw [hf, abs_of_pos hd, div_self hd.ne']
      have hp : 0 < (1 + η ^ 2) ^ α := by positivity
      have hpone : 1 ≤ (1 + η ^ 2) ^ α :=
        one_le_pow₀ (by linarith only [sq_nonneg η])
      have hcube : 0 ≤ η ^ 3 := by positivity
      constructor
      · apply (div_le_iff₀ hp).2
        linarith only [hpone, hcube]
      · calc
          1 ≤ 1 * (1 + η ^ 2) ^ α := by simpa only [one_mul] using hpone
          _ ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right (by linarith only [hcube]) hp.le
    · simp only [abs_zero, zero_div]
      exact mul_pos (sub_pos.mpr hε1) (Real.rpow_pos_of_pos hd ε)
  · intro E _ _ η ε d α T U x y x₀ y₀ hη hηquarter hηε hε hεone
      hd hdhalf hdlo hdhi hT hTinv hTU hbase hx hy
    let s : ℝ := η ^ (2 * α)
    let b : ℝ := (1 + η ^ 2) ^ α
    let a : E := T (x - y)
    let c : E := T (x₀ - y₀)
    have hb : 0 < b := by
      dsimp only [b]
      positivity
    have hfour : 4 * η ^ 2 ≤ η := by
      have hp := mul_nonneg hη.le (show 0 ≤ 1 - 4 * η by linarith only [hηquarter])
      linarith only [hp]
    have hsqη : η ^ 2 ≤ η := by
      linarith only [hfour, sq_nonneg η]
    have hsqone : η ^ 2 ≤ 1 := by
      linarith only [hsqη, hηquarter]
    have hfourε : 4 * η ^ 2 ≤ ε / 8 := hfour.trans hηε
    have hscale : η ^ 2 * s ≤ d := by
      have hs : η ^ (2 * α + 2) = η ^ 2 * s := by
        dsimp only [s]
        rw [pow_add, mul_comm]
      rw [← hs]
      exact hdlo.le
    have herr4 : η ^ 4 * s ≤ η ^ 2 * d := calc
      η ^ 4 * s = η ^ 2 * (η ^ 2 * s) := by ring
      _ ≤ η ^ 2 * d := mul_le_mul_of_nonneg_left hscale (sq_nonneg η)
    have herr6 : η ^ 6 * s ≤ η ^ 2 * d := calc
      η ^ 6 * s = η ^ 2 * (η ^ 4 * s) := by ring
      _ ≤ η ^ 2 * (η ^ 2 * d) := mul_le_mul_of_nonneg_left herr4 (sq_nonneg η)
      _ ≤ 1 * (η ^ 2 * d) := mul_le_mul_of_nonneg_right hsqone (by positivity)
      _ = η ^ 2 * d := one_mul _
    have hx' : ‖T (x - x₀)‖ ≤ η ^ 2 * d := hx.trans herr4
    have hy' : ‖T (y - y₀)‖ ≤ 2 * (η ^ 2 * d) :=
      (hTU (y - y₀)).trans
        (mul_le_mul_of_nonneg_left (hy.trans herr4) (by norm_num))
    have hac : ‖a - c‖ ≤ 3 * (η ^ 2 * d) := by
      have heq : a - c = T (x - x₀) - T (y - y₀) := by
        dsimp only [a, c]
        simp only [map_sub]
        abel
      rw [heq]
      linarith only [norm_sub_le (T (x - x₀)) (T (y - y₀)), hx', hy']
    change |‖c‖ - d| ≤ η ^ 6 * s at hbase
    have hbaseBounds := abs_le.mp hbase
    have hacBounds := abs_le.mp (abs_norm_sub_norm_le a c)
    have haLower : 1 - 4 * η ^ 2 ≤ ‖a‖ / d := by
      apply (le_div_iff₀ hd).2
      linarith only [hbaseBounds.1, hacBounds.1, hac, herr6]
    have haUpper : ‖a‖ / d ≤ 1 + 4 * η ^ 2 := by
      apply (div_le_iff₀ hd).2
      linarith only [hbaseBounds.2, hacBounds.2, hac, herr6]
    let t : ℝ := (ε / 2) * (-Real.log d)
    have hlogη : (1 / 8 : ℝ) ≤ -Real.log η := by
      linarith only [Real.log_le_sub_one_of_pos hη, hηquarter]
    have hsqLog : η ^ 2 ≤ ε * (-Real.log η) := calc
      η ^ 2 ≤ η := hsqη
      _ ≤ ε / 8 := hηε
      _ ≤ ε * (-Real.log η) := by
        have hp := mul_le_mul_of_nonneg_left hlogη hε.le
        linarith only [hp]
    have hlogScale : Real.log d ≤ (2 * (α : ℝ)) * Real.log η := by
      have hh := Real.log_le_log hd hdhi
      rw [Real.log_pow] at hh
      push_cast at hh
      exact hh
    have hlogBase : Real.log (1 + η ^ 2) ≤ η ^ 2 := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + η ^ 2 by positivity)
      linarith only [hh]
    have hlogb : Real.log b ≤ t := calc
      Real.log b = (α : ℝ) * Real.log (1 + η ^ 2) := Real.log_pow _ _
      _ ≤ (α : ℝ) * η ^ 2 := mul_le_mul_of_nonneg_left hlogBase (by positivity)
      _ ≤ (α : ℝ) * (ε * (-Real.log η)) :=
        mul_le_mul_of_nonneg_left hsqLog (by positivity)
      _ = (ε / 2) * (-((2 * (α : ℝ)) * Real.log η)) := by ring
      _ ≤ t := mul_le_mul_of_nonneg_left (neg_le_neg hlogScale) (by positivity)
    have hbExp : b ≤ Real.exp t := by
      have hh := Real.exp_le_exp.mpr hlogb
      rwa [Real.exp_log hb] at hh
    have hlogHalf : Real.log d ≤ -(1 / 2 : ℝ) := calc
      Real.log d ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hd hdhalf
      _ ≤ -(1 / 2 : ℝ) := by
        have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        linarith only [hh]
    have ht : ε / 4 ≤ t := calc
      ε / 4 = (ε / 2) * (1 / 2) := by ring
      _ ≤ t :=
        mul_le_mul_of_nonneg_left
          (show (1 / 2 : ℝ) ≤ -Real.log d by linarith only [hlogHalf])
          (by positivity)
    have hpertExp : 1 + 4 * η ^ 2 ≤ Real.exp t := calc
      1 + 4 * η ^ 2 ≤ t + 1 := by linarith only [hfourε, ht, hε]
      _ ≤ Real.exp t := Real.add_one_le_exp t
    have hbLower : b * d ^ ε ≤ 1 := calc
      b * d ^ ε ≤ Real.exp t * d ^ ε :=
        mul_le_mul_of_nonneg_right hbExp (Real.rpow_nonneg hd.le ε)
      _ = Real.exp ((ε / 2) * Real.log d) := by
        rw [Real.rpow_def_of_pos hd, ← Real.exp_add]
        apply congrArg Real.exp
        dsimp only [t]
        ring
      _ ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (by linarith only [hlogHalf]))
    constructor
    · have hcomp : ‖a‖ / d ≤ b * (‖x - y‖ / d) := calc
        ‖a‖ / d ≤ (b * ‖x - y‖) / d :=
          div_le_div_of_nonneg_right (hT (x - y)) hd.le
        _ = b * (‖x - y‖ / d) := by ring
      have hbound : b * ((1 - ε) * d ^ ε) ≤ b * (‖x - y‖ / d) := calc
        b * ((1 - ε) * d ^ ε) = (b * d ^ ε) * (1 - ε) := by ring
        _ ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right hbLower (sub_nonneg.mpr hεone)
        _ ≤ 1 - 4 * η ^ 2 := by linarith only [hfourε, hε]
        _ ≤ b * (‖x - y‖ / d) := haLower.trans hcomp
      by_contra! hbad
      exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hbad hb)
    · calc
        ‖x - y‖ / d ≤ (b * ‖a‖) / d :=
          div_le_div_of_nonneg_right (hTinv (x - y)) hd.le
        _ = b * (‖a‖ / d) := by ring
        _ ≤ b * (1 + 4 * η ^ 2) := mul_le_mul_of_nonneg_left haUpper hb.le
        _ ≤ Real.exp t * Real.exp t :=
          mul_le_mul hbExp hpertExp (by positivity) (Real.exp_pos t).le
        _ = d ^ (-ε) := by
          rw [← Real.exp_add, Real.rpow_def_of_pos hd]
          apply congrArg Real.exp
          dsimp only [t]
          ring
