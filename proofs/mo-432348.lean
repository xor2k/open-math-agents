import OMAStatements.S_mo_432348
import Mathlib

namespace OMA.P_mo_432348

open MeasureTheory Set OMA.S_mo_432348

/-- unnormalised Gaussian in log-time -/
noncomputable def p0 (x : ℝ) : ℝ := Real.exp (-(1 / 2) * x ^ 2)

noncomputable def Z : ℝ := ∫ x, p0 x

lemma Z_pos : 0 < Z := by
  unfold Z p0
  rw [integral_gaussian]
  exact Real.sqrt_pos.mpr (by positivity)

lemma p0_cont : Continuous p0 := by unfold p0; fun_prop

lemma p0_pos (x : ℝ) : 0 < p0 x := Real.exp_pos _

lemma I0 : Integrable p0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

lemma sh (k : ℕ) (x : ℝ) : Real.exp x ^ k * p0 x = Real.exp ((k : ℝ) ^ 2 / 2) * p0 (x - k) := by
  unfold p0
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma Ik (k : ℕ) : Integrable (fun x => Real.exp x ^ k * p0 x) := by
  have e : (fun x => Real.exp x ^ k * p0 x)
      = fun x => Real.exp ((k : ℝ) ^ 2 / 2) * p0 (x - k) := funext (sh k)
  rw [e]
  exact (I0.comp_sub_right (k : ℝ)).const_mul _

lemma Ik_sin (k : ℕ) :
    Integrable (fun x => Real.exp x ^ k * (p0 x * Real.sin (2 * Real.pi * x))) := by
  apply (Ik k).mono'
  · apply Continuous.aestronglyMeasurable
    have := p0_cont
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.exp_pos x) k),
      abs_of_pos (p0_pos x)]
    have h1 := Real.abs_sin_le_one (2 * Real.pi * x)
    have h2 : 0 < Real.exp x ^ k * p0 x := mul_pos (pow_pos (Real.exp_pos x) k) (p0_pos x)
    have h3 := abs_nonneg (Real.sin (2 * Real.pi * x))
    nlinarith

lemma odd_zero : ∫ x : ℝ, p0 x * Real.sin (2 * Real.pi * x) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => p0 x * Real.sin (2 * Real.pi * x)) volume
  have e : (fun x : ℝ => p0 (-x) * Real.sin (2 * Real.pi * (-x)))
      = fun x => -(p0 x * Real.sin (2 * Real.pi * x)) := by
    funext x
    unfold p0
    rw [mul_neg, Real.sin_neg, neg_sq]; ring
  simp only [e, integral_neg] at h
  linarith

lemma key (k : ℕ) : ∫ x : ℝ, Real.exp x ^ k * (p0 x * Real.sin (2 * Real.pi * x)) = 0 := by
  have e : (fun x : ℝ => Real.exp x ^ k * (p0 x * Real.sin (2 * Real.pi * x)))
      = fun x => (fun u : ℝ => Real.exp ((k : ℝ) ^ 2 / 2) * (p0 u * Real.sin (2 * Real.pi * u)))
        (x - k) := by
    funext x
    have e1 : 2 * Real.pi * (x - k) = 2 * Real.pi * x - k * (2 * Real.pi) := by ring
    simp only
    rw [e1, Real.sin_sub_nat_mul_two_pi, ← mul_assoc, sh k x, mul_assoc]
  rw [e, integral_sub_right_eq_self
    (fun u : ℝ => Real.exp ((k : ℝ) ^ 2 / 2) * (p0 u * Real.sin (2 * Real.pi * u))) (k : ℝ),
    integral_const_mul, odd_zero, mul_zero]

noncomputable def f1 (x : ℝ) : ℝ := p0 x / Z

noncomputable def f2 (x : ℝ) : ℝ := p0 x / Z + p0 x * Real.sin (2 * Real.pi * x) / Z

lemma dens1 : density f1 := by
  refine ⟨Filter.Eventually.of_forall (fun x => div_nonneg (p0_pos x).le Z_pos.le), ?_, ?_⟩
  · unfold f1
    rw [integral_div]
    exact div_self Z_pos.ne'
  · intro k
    have e : (fun x => Real.exp x ^ k * f1 x) = fun x => Real.exp x ^ k * p0 x / Z := by
      funext x; unfold f1; ring
    rw [e]
    exact (Ik k).div_const Z

lemma split2 (k : ℕ) : (fun x => Real.exp x ^ k * f2 x)
    = fun x => Real.exp x ^ k * f1 x
      + Real.exp x ^ k * (p0 x * Real.sin (2 * Real.pi * x)) / Z := by
  funext x; unfold f1 f2; ring

lemma mom2 (k : ℕ) : ∫ x, Real.exp x ^ k * f2 x = ∫ x, Real.exp x ^ k * f1 x := by
  rw [split2, integral_add (dens1.2.2 k) ((Ik_sin k).div_const Z), integral_div, key, zero_div,
    add_zero]

lemma dens2 : density f2 := by
  refine ⟨Filter.Eventually.of_forall (fun x => ?_), ?_, ?_⟩
  · unfold f2
    have h := Real.neg_one_le_sin (2 * Real.pi * x)
    have e : p0 x / Z + p0 x * Real.sin (2 * Real.pi * x) / Z
        = p0 x * (1 + Real.sin (2 * Real.pi * x)) / Z := by ring
    rw [e]
    exact div_nonneg (mul_nonneg (p0_pos x).le (by linarith)) Z_pos.le
  · have h := mom2 0
    simp only [pow_zero, one_mul] at h
    rw [h]; exact dens1.2.1
  · intro k
    rw [split2]
    exact (dens1.2.2 k).add ((Ik_sin k).div_const Z)

lemma mom_eq : moments f1 = moments f2 := by
  funext k
  unfold moments
  exact (mom2 k).symm

/-- uniform density on the interval from 0 to c -/
noncomputable def u (c : ℝ) : ℝ → ℝ := (Icc 0 c).indicator (fun _ => 1 / c)

/-- its survival function -/
noncomputable def Gc (c : ℝ) (x : ℝ) : ℝ := max 0 (c - max x 0) / c

lemma G_le0 {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ≤ 0) : Gc c x = 1 := by
  unfold Gc
  rw [max_eq_right hx, sub_zero, max_eq_right hc.le, div_self hc.ne']

lemma G_mid {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ c) : Gc c x = (c - x) / c := by
  unfold Gc
  rw [max_eq_left hx, max_eq_right (by linarith)]

lemma G_big {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (hx' : c ≤ x) : Gc c x = 0 := by
  unfold Gc
  rw [max_eq_left hx, max_eq_left (by linarith), zero_div]

lemma G_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ Gc c x :=
  div_nonneg (le_max_left _ _) hc.le

lemma G_le_one {c : ℝ} (hc : 0 < c) (x : ℝ) : Gc c x ≤ 1 := by
  unfold Gc
  rw [div_le_one hc]
  exact max_le hc.le (by linarith [le_max_right x 0])

lemma G_cont (c : ℝ) : Continuous (Gc c) := by
  unfold Gc
  exact (continuous_const.max (continuous_const.sub (continuous_id.max continuous_const))).div_const c

lemma tail {c : ℝ} (hc : 0 < c) (x : ℝ) : ∫ y in Ioi x, u c y = Gc c x := by
  unfold u
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const]
  rcases lt_or_ge x 0 with hx | hx
  · have hs : Ioi x ∩ Icc 0 c = Icc 0 c := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith [h.1], h⟩
    rw [hs, G_le0 hc hx.le]
    simp [Measure.real, hc.le, hc.ne']
  · have hs : Ioi x ∩ Icc 0 c = Ioc x c := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
    rw [hs]
    unfold Gc
    rw [max_eq_left hx]
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul]
    rw [max_comm]; ring

lemma densu {c : ℝ} (hc : 0 < c) : density (u c) := by
  refine ⟨Filter.Eventually.of_forall (fun x => ?_), ?_, ?_⟩
  · unfold u
    exact indicator_nonneg (fun _ _ => by positivity) x
  · unfold u
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp [Measure.real, hc.le, hc.ne']
  · intro k
    have e : (fun x => Real.exp x ^ k * u c x)
        = (Icc 0 c).indicator (fun x => Real.exp x ^ k * (1 / c)) := by
      funext x
      unfold u
      by_cases hx : x ∈ Icc 0 c <;> simp [hx]
    rw [e]
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    apply Continuous.integrableOn_Icc
    fun_prop

/-- the two base integrands -/
noncomputable def pc (c : ℝ) (x : ℝ) : ℝ := Real.exp x * p0 x * Gc c x

noncomputable def qc (c : ℝ) (x : ℝ) : ℝ :=
  Real.exp x * (p0 x * Real.sin (2 * Real.pi * x)) * Gc c x

lemma J1 {c : ℝ} (hc : 0 < c) : Integrable (pc c) := by
  have h := Ik 1
  simp only [pow_one] at h
  apply h.mono'
  · apply Continuous.aestronglyMeasurable
    have := p0_cont
    have := G_cont c
    unfold pc
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    unfold pc
    have h2 : 0 < Real.exp x * p0 x := mul_pos (Real.exp_pos x) (p0_pos x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2, abs_of_nonneg (G_nonneg hc x)]
    have := G_le_one hc x
    have := G_nonneg hc x
    nlinarith

lemma J2 {c : ℝ} (hc : 0 < c) : Integrable (qc c) := by
  have h := Ik 1
  simp only [pow_one] at h
  apply h.mono'
  · apply Continuous.aestronglyMeasurable
    have := p0_cont
    have := G_cont c
    unfold qc
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    unfold qc
    have h2 : 0 < Real.exp x * p0 x := mul_pos (Real.exp_pos x) (p0_pos x)
    have e : Real.exp x * (p0 x * Real.sin (2 * Real.pi * x)) * Gc c x
        = (Real.exp x * p0 x) * (Real.sin (2 * Real.pi * x) * Gc c x) := by ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos h2, abs_mul, abs_of_nonneg (G_nonneg hc x)]
    have h1 := Real.abs_sin_le_one (2 * Real.pi * x)
    have h3 := abs_nonneg (Real.sin (2 * Real.pi * x))
    have h4 := G_le_one hc x
    have h5 := G_nonneg hc x
    have h6 : |Real.sin (2 * Real.pi * x)| * Gc c x ≤ 1 := by nlinarith
    nlinarith

lemma tot1 {c : ℝ} (hc : 0 < c) : total f1 (u c) = (∫ x, pc c x) / Z := by
  unfold total
  have e : (fun x => Real.exp x * f1 x * ∫ y in Ioi x, u c y) = fun x => pc c x / Z := by
    funext x
    rw [tail hc x]
    unfold f1 pc; ring
  rw [e, integral_div]

lemma tot2 {c : ℝ} (hc : 0 < c) : total f2 (u c) = ((∫ x, pc c x) + ∫ x, qc c x) / Z := by
  unfold total
  have e : (fun x => Real.exp x * f2 x * ∫ y in Ioi x, u c y)
      = fun x => (pc c x + qc c x) / Z := by
    funext x
    rw [tail hc x]
    unfold f2 pc qc; ring
  rw [e, integral_div, integral_add (J1 hc) (J2 hc)]

lemma Q_zero (F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hF : ∀ f g : ℝ → ℝ, density f → density g → total f g = F (moments f) (moments g))
    {c : ℝ} (hc : 0 < c) : ∫ x, qc c x = 0 := by
  have a1 := hF f1 (u c) dens1 (densu hc)
  have a2 := hF f2 (u c) dens2 (densu hc)
  rw [mom_eq] at a1
  have h : total f1 (u c) = total f2 (u c) := by rw [a1, a2]
  rw [tot1 hc, tot2 hc, div_left_inj' Z_pos.ne'] at h
  linarith

end OMA.P_mo_432348

open OMA.P_mo_432348 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_432348.main := by
  rintro ⟨F, hF⟩
  have h1 := Q_zero F hF (c := 1 / 2) (by norm_num)
  have h2 := Q_zero F hF (c := 1 / 4) (by norm_num)
  have hint : Integrable (fun x => qc (1 / 2) x - qc (1 / 4) x) :=
    (J2 (by norm_num)).sub (J2 (by norm_num))
  have h0 : ∫ x, (qc (1 / 2) x - qc (1 / 4) x) = 0 := by
    rw [integral_sub (J2 (by norm_num)) (J2 (by norm_num)), h1, h2, sub_zero]
  have hform : ∀ x, qc (1 / 2) x - qc (1 / 4) x
      = Real.exp x * p0 x * (Real.sin (2 * Real.pi * x) * (Gc (1 / 2) x - Gc (1 / 4) x)) := by
    intro x; unfold qc; ring
  have hnn : ∀ x, 0 ≤ qc (1 / 2) x - qc (1 / 4) x := by
    intro x
    rw [hform]
    apply mul_nonneg (mul_pos (Real.exp_pos x) (p0_pos x)).le
    rcases le_or_gt x 0 with hx | hx
    · rw [G_le0 (by norm_num) hx, G_le0 (by norm_num) hx]; simp
    rcases le_or_gt (1 / 2) x with hx2 | hx2
    · rw [G_big (by norm_num) hx.le hx2, G_big (by norm_num) hx.le (by linarith)]; simp
    have hs : 0 ≤ Real.sin (2 * Real.pi * x) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have := Real.pi_pos; positivity
      · have := Real.pi_pos; nlinarith
    apply mul_nonneg hs
    rw [G_mid (by norm_num) hx.le hx2.le]
    rcases le_or_gt x (1 / 4) with hx4 | hx4
    · rw [G_mid (by norm_num) hx.le hx4]
      have e : (1 / 2 - x) / (1 / 2) - (1 / 4 - x) / (1 / 4) = 2 * x := by field_simp; ring
      rw [e]; linarith
    · rw [G_big (by norm_num) hx.le hx4.le, sub_zero]
      apply div_nonneg <;> linarith
  have hpos : 0 < ∫ x, (qc (1 / 2) x - qc (1 / 4) x) := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn) hint]
    have hsub : Ioo (0 : ℝ) (1 / 4) ⊆ Function.support (fun x => qc (1 / 2) x - qc (1 / 4) x) := by
      intro x hx
      rw [Function.mem_support, hform]
      have hs : 0 < Real.sin (2 * Real.pi * x) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have := Real.pi_pos; have := hx.1; positivity
        · have := Real.pi_pos; nlinarith [hx.2]
      rw [G_mid (by norm_num) hx.1.le (by linarith [hx.2]), G_mid (by norm_num) hx.1.le hx.2.le]
      have e : (1 / 2 - x) / (1 / 2) - (1 / 4 - x) / (1 / 4) = 2 * x := by field_simp; ring
      rw [e]
      have := hx.1
      have := mul_pos (Real.exp_pos x) (p0_pos x)
      positivity
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    norm_num
  linarith
