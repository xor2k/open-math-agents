import OMAStatements.S_mo_289587
import Mathlib

open OMA.S_mo_289587

private lemma sin_lt_id_pos (r : ℝ) (hr : 0 < r) : Real.sin r < r :=
  Real.sin_lt hr

private lemma id_lt_sinh_pos (r : ℝ) (hr : 0 < r) : r < Real.sinh r := by
  let f : ℝ → ℝ := fun x => Real.sinh x - x
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by unfold f; fun_prop)
      (fun x hx => by
        have hx' : 0 < x := by simpa using hx
        have hd : HasDerivAt f (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x)
        rw [hd.deriv]
        have h1 : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx').ne'
        nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_pos_of_ne_zero h1])
  have hlt : f 0 < f r := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hr.le hr
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [Real.sinh_zero, sub_self]
  have hfr : f r = Real.sinh r - r := rfl
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_289587.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Strict space-form density comparison sin^(n-1) r < r^(n-1) < sinh^(n-1) r
    intro n r hn hr0 hrpi
    have hsp : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
    have hlt1 : Real.sin r < r := sin_lt_id_pos r hr0
    have hlt2 : r < Real.sinh r := id_lt_sinh_pos r hr0
    have hm : n - 1 ≠ 0 := by omega
    exact ⟨pow_pos hsp _, pow_lt_pow_left₀ hlt1 hsp.le hm, pow_lt_pow_left₀ hlt2 hr0.le hm⟩
  · -- (2) Bishop-Gromov ratio monotonicity & common limit 1 at 0+
    have hanti_sin : StrictAntiOn (fun r : ℝ => Real.sin r / r) (Set.Ioo 0 Real.pi) := by
      have hg_neg : ∀ x : ℝ, 0 < x → x < Real.pi → x * Real.cos x - Real.sin x < 0 := fun x hx0 hxpi => by
        let g : ℝ → ℝ := fun t => t * Real.cos t - Real.sin t
        have hanti : StrictAntiOn g (Set.Icc 0 Real.pi) :=
          strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
            (by unfold g; fun_prop)
            (fun t ht => by
              rw [interior_Icc] at ht
              have ht0 : 0 < t := ht.1
              have htpi : t < Real.pi := ht.2
              have hd : HasDerivAt g (1 * Real.cos t + t * (-Real.sin t) - Real.cos t) t :=
                ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t)).fun_sub (Real.hasDerivAt_sin t)
              have hv : 1 * Real.cos t + t * (-Real.sin t) - Real.cos t = -(t * Real.sin t) := by ring
              rw [hd.deriv, hv]
              exact neg_neg_of_pos (mul_pos ht0 (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)))
        have hlt := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hxpi.le⟩ hx0
        dsimp only [g] at hlt; simpa using hlt
      exact strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
        (fun x hx => ((Real.continuous_sin.continuousAt).div continuousAt_id hx.1.ne').continuousWithinAt)
        (fun x hx => by
          rw [interior_Ioo] at hx
          have h := (Real.hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx.1.ne'
          rw [h.deriv]
          exact div_neg_of_neg_of_pos (by linarith [hg_neg x hx.1 hx.2]) (sq_pos_of_pos hx.1))
    have hmono_sinh : StrictMonoOn (fun r : ℝ => Real.sinh r / r) (Set.Ioi 0) := by
      have hh_pos : ∀ x : ℝ, 0 < x → 0 < x * Real.cosh x - Real.sinh x := fun x hx0 => by
        let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
        have hmono : StrictMonoOn h (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0)
            (by unfold h; fun_prop)
            (fun t ht => by
              have ht0 : 0 < t := by simpa using ht
              have hd : HasDerivAt h (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
                ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
              have hv : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
              rw [hd.deriv, hv]
              exact mul_pos ht0 (Real.sinh_pos_iff.mpr ht0))
        have hlt := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx0.le hx0
        dsimp only [h] at hlt; simpa using hlt
      exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun x hx => ((Real.continuous_sinh.continuousAt).div continuousAt_id (show 0 < x from hx).ne').continuousWithinAt)
        (fun x hx => by
          rw [interior_Ioi] at hx
          have hx0 : 0 < x := hx
          have h := (Real.hasDerivAt_sinh x).fun_div (hasDerivAt_id' x) hx0.ne'
          rw [h.deriv]
          exact div_pos (by linarith [hh_pos x hx0]) (sq_pos_of_pos hx0))
    have hlim_sin : Filter.Tendsto (fun r : ℝ => Real.sin r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun r hr => (show 0 < r from hr).ne')
      rw [Real.cos_zero] at hd
      exact hd.congr fun r => by simp [smul_eq_mul, div_eq_inv_mul]
    have hlim_sinh : Filter.Tendsto (fun r : ℝ => Real.sinh r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun r hr => (show 0 < r from hr).ne')
      rw [Real.cosh_zero] at hd
      exact hd.congr fun r => by simp [smul_eq_mul, div_eq_inv_mul]
    exact ⟨hanti_sin, hmono_sinh, hlim_sin, hlim_sinh⟩
  · -- (3) Exact 2D ball-area comparison
    intro r hr0 hrpi
    have hi1 : (∫ s in (0 : ℝ)..r, Real.sin s) = 1 - Real.cos r := by
      rw [integral_sin, Real.cos_zero]
    have hi2 : (∫ s in (0 : ℝ)..r, s) = r ^ 2 / 2 := by
      have h := integral_id (a := (0 : ℝ)) (b := r)
      simp [h]
    have hi3 : (∫ s in (0 : ℝ)..r, Real.sinh s) = Real.cosh r - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => Real.hasDerivAt_cosh s)
        (Real.continuous_sinh.continuousOn.intervalIntegrable (μ := MeasureTheory.volume)),
        Real.cosh_zero]
    have hlt1 : 1 - Real.cos r < r ^ 2 / 2 := by
      rw [← hi1, ← hi2]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr0
        (Real.continuous_sin.continuousOn) (continuousOn_id)
        (fun s hs => (sin_lt_id_pos s hs.1).le)
        ⟨r / 2, ⟨by linarith, by linarith⟩, sin_lt_id_pos (r / 2) (by linarith)⟩
    have hlt2 : r ^ 2 / 2 < Real.cosh r - 1 := by
      rw [← hi2, ← hi3]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr0
        (continuousOn_id) (Real.continuous_sinh.continuousOn)
        (fun s hs => (id_lt_sinh_pos s hs.1).le)
        ⟨r / 2, ⟨by linarith, by linarith⟩, id_lt_sinh_pos (r / 2) (by linarith)⟩
    exact ⟨hi1, hi2, hi3, hlt1, hlt2⟩
  · -- (4) Euclidean volume ratio scale invariance
    intro n ω c r hω hc hr
    exact div_self (mul_ne_zero hω.ne' (pow_ne_zero n (mul_pos hc hr).ne'))
