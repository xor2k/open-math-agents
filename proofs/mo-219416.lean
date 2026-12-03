import OMAStatements.S_mo_219416
import Mathlib

private lemma linear_antideriv {f : ℝ → ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) (c d : ℝ) (t : ℝ) :
    HasDerivAt (fun x => (c * x + d) * (-deriv f x) + c * f x)
      ((c * t + d) * (-deriv (deriv f) t)) t := by
  have h1 : HasDerivAt (fun x => c * x + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  have h2 : HasDerivAt (fun x => -deriv f x) (-deriv (deriv f) t) t :=
    (hf2 t).hasDerivAt.neg
  have h3 : HasDerivAt (fun x => c * f x) (c * deriv f t) t :=
    (hf1 t).hasDerivAt.const_mul c
  exact ((h1.mul h2).add h3).congr_deriv (by ring)

private lemma integral_linear_mul_neg_d2 {f : ℝ → ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) (hf2c : Continuous (deriv (deriv f)))
    (c d a b : ℝ) :
    ∫ t in a..b, (c * t + d) * (-deriv (deriv f) t) =
      ((c * b + d) * (-deriv f b) + c * f b) -
      ((c * a + d) * (-deriv f a) + c * f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    exact linear_antideriv hf1 hf2 c d t
  · exact (((continuous_const.mul continuous_id).add continuous_const).mul hf2c.neg).intervalIntegrable a b

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  let G : ℝ → ℝ → ℝ := fun s t =>
    min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
  refine ⟨G, ?_, ?_, ?_⟩
  · intro s t; rfl
  · intro f hf hf0 hf1 hfd0 hfd1 s hs
    have hf_succ : ContDiff ℝ ((1 : ℕ∞) + 1) f := hf
    have h_diff1 : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf_succ).1
    have h_cd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_succ).2.2
    have h_cd1_succ : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv f) := h_cd1
    have h_diff2 : Differentiable ℝ (deriv f) := (contDiff_succ_iff_deriv.mp h_cd1_succ).1
    have h_cd0 : ContDiff ℝ 0 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp h_cd1_succ).2.2
    have h_cont2 : Continuous (deriv (deriv f)) := contDiff_zero.mp h_cd0
    have hG_cont : Continuous (fun t => G s t * (-deriv (deriv f) t)) := by
      refine Continuous.mul ?_ h_cont2.neg
      dsimp [G]
      fun_prop
    have h_split :
        (∫ t in (0 : ℝ)..s, G s t * (-deriv (deriv f) t)) +
          (∫ t in s..1, G s t * (-deriv (deriv f) t)) =
          ∫ t in (0 : ℝ)..1, G s t * (-deriv (deriv f) t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable 0 s) (hG_cont.intervalIntegrable s 1)
    rw [← h_split]
    let c1 : ℝ := 1 - s + s * (1 - s) * (1 - 2 * s)
    let d1 : ℝ := -s * (1 - s) ^ 2
    let c2 : ℝ := -s + s * (1 - s) * (1 - 2 * s)
    let d2 : ℝ := s - s * (1 - s) ^ 2
    have h_int1 :
        ∫ t in (0 : ℝ)..s, G s t * (-deriv (deriv f) t) =
          ∫ t in (0 : ℝ)..s, (c1 * t + d1) * (-deriv (deriv f) t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.1] at ht
      dsimp [G, c1, d1]
      rw [min_eq_right ht.2]
      ring
    have h_int2 :
        ∫ t in s..1, G s t * (-deriv (deriv f) t) =
          ∫ t in s..1, (c2 * t + d2) * (-deriv (deriv f) t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.2] at ht
      dsimp [G, c2, d2]
      rw [min_eq_left ht.1]
      ring
    rw [h_int1, h_int2,
      integral_linear_mul_neg_d2 h_diff1 h_diff2 h_cont2 c1 d1 0 s,
      integral_linear_mul_neg_d2 h_diff1 h_diff2 h_cont2 c2 d2 s 1,
      hf0, hf1, hfd0, hfd1]
    dsimp [c1, d1, c2, d2]
    ring
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [G]
      rw [min_eq_left (le_of_lt ht.1)]
      ring
    · dsimp [G]
      rw [min_eq_right (le_of_lt ht.2)]
      ring
    · let p1 : ℝ → ℝ := fun s => s - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
      have hp1 : HasDerivAt p1 0 0 := by
        have h_id : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
        have h1 : HasDerivAt (fun s : ℝ => s - s * t) (1 - 1 * t) 0 :=
          h_id.sub (h_id.mul_const t)
        have h_1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 :=
          ((hasDerivAt_const 0 (1 : ℝ)).sub h_id).congr_deriv (by norm_num)
        have h_1ms2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (2 * (1 - 0) ^ 1 * (-1)) 0 :=
          h_1ms.pow 2
        have h2 : HasDerivAt (fun s : ℝ => s * (1 - s) ^ 2)
            (1 * (1 - 0) ^ 2 + 0 * (2 * (1 - 0) ^ 1 * (-1))) 0 :=
          h_id.mul h_1ms2
        have h_1m2s : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) 0 :=
          ((hasDerivAt_const 0 (1 : ℝ)).sub (h_id.const_mul 2)).congr_deriv (by norm_num)
        have h3 : HasDerivAt (fun s : ℝ => s * (1 - s) * (1 - 2 * s) * t)
            (((1 * (1 - 0) + 0 * (-1)) * (1 - 2 * 0) + 0 * (1 - 0) * (-2)) * t) 0 :=
          (((h_id.mul h_1ms).mul h_1m2s).mul_const t)
        exact ((h1.sub h2).add h3).congr_deriv (by ring)
      have hev1 : (fun s => G s t) =ᶠ[nhds 0] p1 := by
        filter_upwards [Iio_mem_nhds ht.1] with s hs
        dsimp [G, p1]
        rw [min_eq_left (le_of_lt hs)]
      exact (hp1.congr_of_eventuallyEq hev1).hasDerivWithinAt
    · let p2 : ℝ → ℝ := fun s => t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
      have hp2 : HasDerivAt p2 0 1 := by
        have h_id : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id 1
        have h1 : HasDerivAt (fun s : ℝ => t - s * t) (0 - 1 * t) 1 :=
          (hasDerivAt_const 1 t).sub (h_id.mul_const t)
        have h_1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1) 1 :=
          ((hasDerivAt_const 1 (1 : ℝ)).sub h_id).congr_deriv (by norm_num)
        have h_1ms2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (2 * (1 - 1) ^ 1 * (-1)) 1 :=
          h_1ms.pow 2
        have h2 : HasDerivAt (fun s : ℝ => s * (1 - s) ^ 2)
            (1 * (1 - 1) ^ 2 + 1 * (2 * (1 - 1) ^ 1 * (-1))) 1 :=
          h_id.mul h_1ms2
        have h_1m2s : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) 1 :=
          ((hasDerivAt_const 1 (1 : ℝ)).sub (h_id.const_mul 2)).congr_deriv (by norm_num)
        have h3 : HasDerivAt (fun s : ℝ => s * (1 - s) * (1 - 2 * s) * t)
            (((1 * (1 - 1) + 1 * (-1)) * (1 - 2 * 1) + 1 * (1 - 1) * (-2)) * t) 1 :=
          (((h_id.mul h_1ms).mul h_1m2s).mul_const t)
        exact ((h1.sub h2).add h3).congr_deriv (by ring)
      have hev2 : (fun s => G s t) =ᶠ[nhds 1] p2 := by
        filter_upwards [Ioi_mem_nhds ht.2] with s hs
        dsimp [G, p2]
        rw [min_eq_right (le_of_lt hs)]
      exact (hp2.congr_of_eventuallyEq hev2).hasDerivWithinAt
