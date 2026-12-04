import OMAStatements.S_mo_369233

open OMA.S_mo_369233
open Set MeasureTheory

lemma weight_cont (p q : ℕ) : Continuous (weight p q) := by
  unfold weight
  fun_prop

lemma weight_abs_le (p q : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |weight p q u| ≤ 1 := by
  have hs : Real.sqrt (1 - u ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
      _ = 1 := Real.sqrt_one
  rw [weight, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hu)
    (pow_nonneg (Real.sqrt_nonneg _) _) (pow_le_one₀ (Real.sqrt_nonneg _) hs)

theorem OMA.solution : type_of% @OMA.S_mo_369233.main := by
  intro p q hp hq a b hab φ ψ hcont hder hode
  have hsqrt (t : ℝ) (ht : t ∈ Icc a b) :
      Real.sqrt (1 - (deriv φ t)^2) = deriv ψ t := by
    rw [show 1 - (deriv φ t)^2 = (deriv ψ t)^2 by linarith [(hode t ht).2.2.2],
      Real.sqrt_sq_eq_abs, abs_of_pos (hode t ht).2.1]
  have hspeed (t : ℝ) (ht : t ∈ Icc a b) : |deriv φ t| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [(hode t ht).2.2.2, sq_nonneg (deriv ψ t)]
  have heq (t : ℝ) (ht : t ∈ Icc a b) :
      (φ t)^(p-1) * (ψ t)^(q-1) = weight p q (deriv φ t) * deriv (deriv φ) t := by
    rw [weight, hsqrt t ht, ← (hode t ht).2.2.1]
    ring
  have hsub :
      (∫ t in a..b, weight p q (deriv φ t) * deriv (deriv φ) t) =
        ∫ u in deriv φ a..deriv φ b, weight p q u := by
    exact intervalIntegral.integral_comp_mul_deriv
      (f := deriv φ) (f' := deriv (deriv φ)) (g := weight p q)
      (by
        rw [uIcc_of_le hab.le]
        exact fun t ht => (hder t ht).2.2)
      (by simpa only [uIcc_of_le hab.le] using hcont)
      (weight_cont p q)
  have hbal :
      (∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)) =
        ∫ u in deriv φ a..deriv φ b, weight p q u := by
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    exact heq t ht
  have ha := hspeed a ⟨le_rfl, hab.le⟩
  have hb := hspeed b ⟨hab.le, le_rfl⟩
  have hu : uIcc (deriv φ a) (deriv φ b) ⊆ Icc (-1 : ℝ) 1 := by
    intro u hu'
    change u ∈ Icc (min (deriv φ a) (deriv φ b)) (max (deriv φ a) (deriv φ b)) at hu'
    exact ⟨(le_min (abs_le.mp ha).1 (abs_le.mp hb).1).trans hu'.1,
      hu'.2.trans (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)⟩
  have hbound : |∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)| ≤ 2 := by
    rw [hbal, ← Real.norm_eq_abs]
    calc
      _ ≤ 1 * |deriv φ b - deriv φ a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu'
        rw [Real.norm_eq_abs]
        exact weight_abs_le p q (abs_le.mpr (hu (uIoc_subset_uIcc hu')))
      _ ≤ 2 := by
        rw [one_mul]
        apply abs_le.mpr
        obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
        obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
        constructor <;> linarith
  refine ⟨hbal, hbound, ?_⟩
  intro c hc hforcing
  have hφ : ContinuousOn φ (Icc a b) :=
    fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
  have hψ : ContinuousOn ψ (Icc a b) :=
    fun t ht => (hder t ht).2.1.continuousAt.continuousWithinAt
  have hcf : ContinuousOn (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) (Icc a b) :=
    (hφ.pow _).mul (hψ.pow _)
  have hfi : IntervalIntegrable (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) volume a b :=
    (by simpa only [uIcc_of_le hab.le] using hcf :
      ContinuousOn (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) (uIcc a b)).intervalIntegrable
  have hlow :
      (∫ _t in a..b, c) ≤ ∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1) := by
    exact intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const) hfi hforcing
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  apply (le_div_iff₀ hc).2
  exact hlow.trans ((le_abs_self _).trans hbound)
