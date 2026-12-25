import OMAStatements.S_mo_225193
import Mathlib

open OMA.S_mo_225193

private lemma deriv2_cos_lin (a b θ : ℝ) :
    deriv (deriv (fun t : ℝ => Real.cos (a * t + b))) θ = -(a ^ 2 * Real.cos (a * θ + b)) := by
  have hd1 : deriv (fun t : ℝ => Real.cos (a * t + b)) = fun t : ℝ => -a * Real.sin (a * t + b) :=
    funext fun t => by
      have hin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
        simpa using ((hasDerivAt_id' t).const_mul a).add_const b
      have h := (Real.hasDerivAt_cos (a * t + b)).comp t hin
      have hv : -Real.sin (a * t + b) * a = -a * Real.sin (a * t + b) := by ring
      exact (hv ▸ h).deriv
  rw [hd1]
  have hin : HasDerivAt (fun s : ℝ => a * s + b) a θ := by
    simpa using ((hasDerivAt_id' θ).const_mul a).add_const b
  have h := ((Real.hasDerivAt_sin (a * θ + b)).comp θ hin).const_mul (-a)
  have hv : -a * (Real.cos (a * θ + b) * a) = -(a ^ 2 * Real.cos (a * θ + b)) := by ring
  exact (hv ▸ h).deriv

private lemma deriv2_sin_mul (a θ : ℝ) :
    deriv (deriv (fun t : ℝ => Real.sin (a * t))) θ = -(a ^ 2 * Real.sin (a * θ)) := by
  have hd1 : deriv (fun t : ℝ => Real.sin (a * t)) = fun t : ℝ => a * Real.cos (a * t) :=
    funext fun t => by
      have hin : HasDerivAt (fun s : ℝ => a * s) a t := by
        simpa using (hasDerivAt_id' t).const_mul a
      have h := (Real.hasDerivAt_sin (a * t)).comp t hin
      have hv : Real.cos (a * t) * a = a * Real.cos (a * t) := by ring
      exact (hv ▸ h).deriv
  rw [hd1]
  have hin : HasDerivAt (fun s : ℝ => a * s) a θ := by
    simpa using (hasDerivAt_id' θ).const_mul a
  have h := ((Real.hasDerivAt_cos (a * θ)).comp θ hin).const_mul a
  have hv : a * (-Real.sin (a * θ) * a) = -(a ^ 2 * Real.sin (a * θ)) := by ring
  exact (hv ▸ h).deriv

private lemma integral_cos_int_mul_two_pi (k : ℤ) (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ)) = 0 := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ :=
    fun θ _ => by
      have hin : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) θ := by
        simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
      have h := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hin).div_const (k : ℝ)
      have hv : Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * θ) := by
        field_simp [hkr]
      rwa [hv] at h
  have hc : Continuous (fun t : ℝ => Real.cos ((k : ℝ) * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))]
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * k)
  simp [hs]

theorem OMA.solution : type_of% @OMA.S_mo_225193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) S^1 periodicity and eigenvalue n^2
    intro n θ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_add, show (n : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) from rfl]
      exact Real.cos_add_nat_mul_two_pi _ n
    · rw [mul_add]
      exact Real.sin_add_nat_mul_two_pi _ n
    · have := deriv2_cos_lin (n : ℝ) 0 θ
      simp only [add_zero] at this; rw [this, neg_neg]
    · rw [deriv2_sin_mul (n : ℝ) θ, neg_neg]
  · -- (2) Orthogonality of distinct cosine modes on [0, 2 pi]
    intro n m hnm
    have hprod : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
        fun θ : ℝ => (1 / 2 : ℝ) * (Real.cos (((n : ℤ) - (m : ℤ) : ℤ) * θ) +
          Real.cos (((n : ℤ) + (m : ℤ) : ℤ) * θ)) := funext fun θ => by
      push_cast
      have h1 := Real.cos_sub ((n : ℝ) * θ) ((m : ℝ) * θ)
      have h2 := Real.cos_add ((n : ℝ) * θ) ((m : ℝ) * θ)
      rw [show ((n : ℝ) - (m : ℝ)) * θ = (n : ℝ) * θ - (m : ℝ) * θ by ring,
          show ((n : ℝ) + (m : ℝ)) * θ = (n : ℝ) * θ + (m : ℝ) * θ by ring, h1, h2]
      ring
    rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) - (m : ℤ) : ℤ) * θ)).continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) + (m : ℤ) : ℤ) * θ)).continuousOn.intervalIntegrable (μ := MeasureTheory.volume)),
      integral_cos_int_mul_two_pi ((n : ℤ) - (m : ℤ)) (by omega),
      integral_cos_int_mul_two_pi ((n : ℤ) + (m : ℤ)) (by omega)]
    norm_num
  · -- (3) Norm squared pi for n >= 1
    intro n hn
    have hprod : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) ^ 2) =
        fun θ : ℝ => (1 / 2 : ℝ) * (1 + Real.cos (((2 * n : ℕ) : ℤ) * θ)) := funext fun θ => by
      push_cast
      rw [show 2 * (n : ℝ) * θ = 2 * ((n : ℝ) * θ) by ring, Real.cos_two_mul]
      ring
    rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (continuous_const.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((2 * n : ℕ) : ℤ) * θ)).continuousOn.intervalIntegrable (μ := MeasureTheory.volume)),
      intervalIntegral.integral_const,
      integral_cos_int_mul_two_pi ((2 * n : ℕ) : ℤ) (by omega)]
    simp [smul_eq_mul]
  · -- (4) Additive separation of variables
    intro X L φ lam f μ x θ hlin hφ hf
    have hl : L (fun y => φ y * f θ) x = f θ * L φ x := by
      have : (fun y => φ y * f θ) = fun y => f θ * φ y := funext fun y => mul_comm _ _
      rw [this, hlin (f θ)]
    rw [hl]
    linear_combination f θ * hφ + φ x * hf
  · -- (5) Sasaki horizontal-vertical Pythagoras inequality and equality
    intro p q uH uV
    have hv_nn : 0 ≤ ∑ j : Fin q, uV j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨by linarith, ?_, ?_⟩
    · intro heq
      have hv0 : ∑ j : Fin q, uV j ^ 2 = 0 := by linarith
      funext j
      have := Finset.single_le_sum (f := fun k : Fin q => uV k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    · rintro rfl; simp
  · -- (6) Flat T^1 T^2 = T^3 Sasaki eigenfunction
    intro j k n x y θ
    have h1 := deriv2_cos_lin (j : ℝ) ((k : ℝ) * y + (n : ℝ) * θ) x
    have h2 : deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * s + (n : ℝ) * θ))) y =
        -((k : ℝ) ^ 2 * Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * θ)) := by
      have := deriv2_cos_lin (k : ℝ) ((j : ℝ) * x + (n : ℝ) * θ) y
      convert this using 2 <;> ring_nf
    have h3 : deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * s))) θ =
        -((n : ℝ) ^ 2 * Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * θ)) := by
      have := deriv2_cos_lin (n : ℝ) ((j : ℝ) * x + (k : ℝ) * y) θ
      convert this using 2 <;> ring_nf
    have h1' : deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * s + (k : ℝ) * y + (n : ℝ) * θ))) x =
        -((j : ℝ) ^ 2 * Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * θ)) := by
      simpa [add_assoc] using h1
    rw [h1', h2, h3]; ring
