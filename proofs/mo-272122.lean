import OMAStatements.S_mo_272122
open OMA.S_mo_272122
open MeasureTheory Set
open scoped ENNReal NNReal

lemma intervalConstNorm (a b r c : ℝ) (hr : 0 < r) (hab : a < b) (hc : 0 ≤ c) :
    eLpNorm ((Icc a b).indicator (fun _ => c)) (ENNReal.ofReal r) volume =
      ENNReal.ofReal (c * (b - a) ^ (1 / r)) := by
  rw [eLpNorm_indicator_const measurableSet_Icc (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top, Real.volume_Icc, ENNReal.toReal_ofReal hr.le,
    ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab), ← ofReal_norm,
    Real.norm_eq_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]

lemma intervalLogBound (R m x : ℝ) (hR : 0 < R) (hlog : 0 ≤ Real.log R)
    (hm : 0 ≤ m) (hx : x ∈ Icc 0 R) :
    Real.log R / (3 * R) ^ m * R ≤
      logPotential m ((Icc (2 * R) (3 * R)).indicator (fun _ => (1 : ℝ))) x := by
  let s := Icc (2 * R) (3 * R)
  let d : ℝ → ℝ := fun y => |y - x|
  have hdist (y : ℝ) (hy : y ∈ s) : R ≤ d y ∧ d y ≤ 3 * R := by
    change 2 * R ≤ y ∧ y ≤ 3 * R at hy
    rcases hy with ⟨hy₁, hy₂⟩
    rcases hx with ⟨hx₁, hx₂⟩
    have h : 0 ≤ y - x := by linarith
    dsimp [d]
    rw [abs_of_nonneg h]
    constructor <;> linarith
  have hdpos (y : ℝ) (hy : y ∈ s) : 0 < d y := hR.trans_le (hdist y hy).1
  have hcont : ContinuousOn d s := (continuous_id.sub continuous_const).abs.continuousOn
  have hint : IntegrableOn (fun y => Real.log (d y) / (d y) ^ m) s volume := by
    apply ContinuousOn.integrableOn_Icc
    exact (hcont.log (fun y hy => (hdpos y hy).ne')).div
      (hcont.rpow_const (fun _ _ => Or.inr hm))
      (fun y hy => (Real.rpow_pos_of_pos (hdpos y hy) m).ne')
  have hs : MeasurableSet s := measurableSet_Icc
  have hsvol : volume s = ENNReal.ofReal R := by
    change volume (Icc (2 * R) (3 * R)) = _
    rw [Real.volume_Icc, show 3 * R - 2 * R = R by ring]
  have hmono : (∫ y in s, Real.log R / (3 * R) ^ m ∂volume) ≤
      ∫ y in s, Real.log (d y) / (d y) ^ m ∂volume := by
    apply setIntegral_mono_on (integrableOn_const (by rw [hsvol]; exact ENNReal.ofReal_ne_top))
      hint hs
    intro y hy
    have hdp := Real.rpow_pos_of_pos (hdpos y hy) m
    exact (div_le_div_of_nonneg_left hlog hdp
      (Real.rpow_le_rpow (hdpos y hy).le (hdist y hy).2 hm)).trans
      (div_le_div_of_nonneg_right (Real.log_le_log hR (hdist y hy).1) hdp.le)
  rw [setIntegral_const, Measure.real, hsvol, ENNReal.toReal_ofReal hR.le,
    smul_eq_mul, mul_comm R] at hmono
  unfold logPotential
  have heq : (fun y => s.indicator (fun _ => (1 : ℝ)) y * Real.log (d y) / (d y) ^ m) =
      s.indicator (fun y => Real.log (d y) / (d y) ^ m) := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy, Set.indicator_of_mem, Set.indicator_of_notMem]
  change _ ≤ ∫ y, s.indicator (fun _ => (1 : ℝ)) y * Real.log (d y) / (d y) ^ m
  rw [heq, integral_indicator hs]
  exact hmono

theorem OMA.solution : type_of% @OMA.S_mo_272122.main := by
  intro p q hp hpq
  rintro ⟨C, hC⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans hpq
  let m := 1 + 1 / q - 1 / p
  have hm : 0 ≤ m := by
    have h₁ : 1 / p < 1 := (div_lt_iff₀ hp0).2 (by simpa using hp)
    have h₂ : 0 < 1 / q := by positivity
    dsimp [m]
    linarith
  let K := (C : ℝ) * (3 : ℝ) ^ m + 1
  let R := Real.exp K
  have hR : 0 < R := Real.exp_pos _
  have hlog_eq : Real.log R = K := Real.log_exp _
  have hlog : 0 ≤ Real.log R := by
    rw [hlog_eq]
    dsimp [K]
    positivity
  let c := Real.log R / (3 * R) ^ m * R
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  let f : ℝ → ℝ := (Icc (2 * R) (3 * R)).indicator (fun _ => 1)
  let g : ℝ → ℝ := (Icc 0 R).indicator (fun _ => c)
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    memLp_indicator_const _ measurableSet_Icc _ (Or.inr (by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top))
  have hg : eLpNorm g (ENNReal.ofReal q) volume ≤
      eLpNorm (logPotential m f) (ENNReal.ofReal q) volume := by
    apply eLpNorm_mono
    intro x
    change ‖(Icc 0 R).indicator (fun _ => c) x‖ ≤ ‖logPotential m f x‖
    by_cases hx : x ∈ Icc 0 R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hc, Real.norm_eq_abs]
      exact (intervalLogBound R m x hR hlog hm hx).trans (le_abs_self _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have hgn : eLpNorm g (ENNReal.ofReal q) volume =
      ENNReal.ofReal (c * R ^ (1 / q)) := by
    simpa only [g, sub_zero] using intervalConstNorm 0 R q c hq0 hR hc
  have hfn : eLpNorm f (ENNReal.ofReal p) volume =
      ENNReal.ofReal (R ^ (1 / p)) := by
    simpa only [f, show 3 * R - 2 * R = R by ring, one_mul] using
      intervalConstNorm (2 * R) (3 * R) p 1 hp0 (by linarith) zero_le_one
  have hle := hg.trans (hC f hf)
  rw [hgn, hfn, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at hle
  have hrle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hpow : R * R ^ (1 / q) = R ^ m * R ^ (1 / p) := by
    calc
      R * R ^ (1 / q) = R ^ (1 + 1 / q) := by rw [Real.rpow_add hR, Real.rpow_one]
      _ = R ^ (m + 1 / p) := by congr 1 <;> dsimp [m] <;> ring
      _ = _ := Real.rpow_add hR _ _
  have hscale : c * R ^ (1 / q) = Real.log R / (3 : ℝ) ^ m * R ^ (1 / p) := by
    dsimp [c]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le, mul_assoc, hpow]
    have hn : R ^ m ≠ 0 := (Real.rpow_pos_of_pos hR m).ne'
    field_simp
  rw [hscale] at hrle
  have hcancel := le_of_mul_le_mul_right hrle (Real.rpow_pos_of_pos hR (1 / p))
  have hK := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) m)).mp hcancel
  rw [hlog_eq] at hK
  dsimp [K] at hK
  linarith
