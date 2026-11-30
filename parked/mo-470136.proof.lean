import OMAStatements.S_mo_470136
import Mathlib

/-
PARKED proof file (see progress.txt). The statement is true. What is proved here:
the complex event is contained in the real event (|x^c + y^c| is at most x^a + y^a and
|z^c| = z^a), the measure-theoretic reduction of the strict inequality, and `strict_set`
(an open ball around an explicit isosceles triangle with b log(y/x) = pi, where the real
event holds strictly and the complex one fails strictly). The only missing lemma is
  * `real_formula`: the known result of the linked question, P(x^a + y^a at least z^a)
    is (at most) 1/a^2 for real a at least 1, stated for this exact event and measure.
    A paper proof is in progress.txt (the map (A, B) to (log(sin C / sin A), log(sin C / sin B))
    on the triangle angles has Jacobian cot A cot B + cot B cot C + cot C cot A = 1).
-/

namespace OMA.P_mo_470136

open OMA.S_mo_470136 MeasureTheory Real

/-- MISSING LEMMA 1 (linked MathOverflow result, the case b = 0): for real a at least 1,
P(x^a + y^a at least z^a) for three independent uniform points on the circle is 1/a^2;
only the upper bound is needed. -/
lemma real_formula (a : ℝ) (ha : 1 ≤ a) :
    volume {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ≤
      ENNReal.ofReal ((2 * π) ^ 3 / a ^ 2) := by
  sorry

lemma chord_nonneg (s t : ℝ) : 0 ≤ chord s t := by
  unfold chord; positivity

lemma holds_mono (a b x y z : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Holds ((a : ℂ) + (b : ℂ) * Complex.I) x y z → Holds (a : ℂ) x y z := by
  unfold Holds
  intro h
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have nrm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ = t ^ a := by
    intro t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg ht (by rw [hre]; linarith), hre]
  have r : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ^ (a : ℂ) = ((t ^ a : ℝ) : ℂ) :=
    fun t ht => (Complex.ofReal_cpow ht a).symm
  rw [r z hz, r x hx, r y hy, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg hz _),
    Real.norm_of_nonneg (add_nonneg (rpow_nonneg hx _) (rpow_nonneg hy _))]
  calc z ^ a = ‖(z : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ := (nrm z hz).symm
    _ ≤ _ := h
    _ ≤ _ := norm_add_le _ _
    _ = x ^ a + y ^ a := by rw [nrm x hx, nrm y hy]

lemma event_mono (a b : ℝ) (ha : 1 ≤ a) (θ : Fin 3 → ℝ) :
    Event ((a : ℂ) + (b : ℂ) * Complex.I) θ → Event (a : ℂ) θ := by
  unfold Event
  dsimp only
  split_ifs <;> exact holds_mono a b _ _ _ ha (chord_nonneg _ _) (chord_nonneg _ _)
    (chord_nonneg _ _)

/-- The norm of `A^c + B^c` when `b log (B/A) = π`. -/
lemma norm_cpow_sum (a b A B : ℝ) (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B)
    (hπ : b * Real.log (B / A) = π) :
    ‖(A : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (B : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ =
      B ^ a - A ^ a := by
  set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hc
  set r := B / A with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hA]; exact hAB
  have hr0 : 0 < r := by linarith
  have hBr : B = A * r := by rw [hr]; field_simp
  have hrc : (r : ℂ) ^ c = -((r ^ a : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr0.ne'), ← Complex.ofReal_log hr0.le]
    have : (Real.log r : ℂ) * c = ((a * Real.log r : ℝ) : ℂ) + (π : ℂ) * Complex.I := by
      rw [hc, ← hπ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hr0, mul_comm (Real.log r) a]
    ring
  have hBc : (B : ℂ) ^ c = (A : ℂ) ^ c * (r : ℂ) ^ c := by
    rw [hBr, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hr0.le]
  have hnA : ‖(A : ℂ) ^ c‖ = A ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hA.le (by rw [hc]; simp; linarith)]
    rw [hc]; simp
  rw [hBc, hrc]
  have : (A : ℂ) ^ c + (A : ℂ) ^ c * -((r ^ a : ℝ) : ℂ) = (A : ℂ) ^ c * ((1 - r ^ a : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_mul, hnA, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by have := Real.one_lt_rpow hr1 (by linarith : (0 : ℝ) < a); linarith), hBr,
    Real.mul_rpow hA.le hr0.le]
  ring

lemma holds_real_iff (a x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Holds (a : ℂ) x y z ↔ z ^ a ≤ x ^ a + y ^ a := by
  unfold Holds
  have r : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ^ (a : ℂ) = ((t ^ a : ℝ) : ℂ) :=
    fun t ht => (Complex.ofReal_cpow ht a).symm
  rw [r z hz, r x hx, r y hy, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg hz _),
    Real.norm_of_nonneg (add_nonneg (rpow_nonneg hx _) (rpow_nonneg hy _))]

lemma holds_cpx_iff (a b x y z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) :
    Holds ((a : ℂ) + (b : ℂ) * Complex.I) x y z ↔
      z ^ a ≤ ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (y : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  unfold Holds
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hz (by simp; linarith)]
  simp

lemma chord_cont : Continuous fun p : ℝ × ℝ => chord p.1 p.2 := by
  unfold chord; fun_prop

/-- The point: an inscribed triangle with chords `2 sin t < 2 cos (t/2) = 2 cos (t/2)` and
`b log (cos (t/2) / sin t) = π`. -/
lemma good_t (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ π / 3 ∧ b * Real.log (Real.cos (t / 2) / Real.sin t) = π := by
  set t1 := min (π / 3) ((1 / 2) * Real.exp (-(π / b))) with ht1
  have ht1pos : 0 < t1 := lt_min (by positivity) (by positivity)
  have ht1le : t1 ≤ π / 3 := min_le_left _ _
  have hsin : ∀ t, 0 < t → t ≤ π / 3 → 0 < Real.sin t := fun t h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcos : ∀ t, 0 < t → t ≤ π / 3 → 0 < Real.cos (t / 2) := fun t h1 h2 =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let g : ℝ → ℝ := fun t => b * Real.log (Real.cos (t / 2) / Real.sin t)
  have hg : ContinuousOn g (Set.Icc t1 (π / 3)) := by
    intro t ht
    have h1 := hsin t (by linarith [ht.1]) ht.2
    have h2 := hcos t (by linarith [ht.1]) ht.2
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt (fun t => Real.cos (t / 2) / Real.sin t) t := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop) h1.ne'
    exact (this.log (div_pos h2 h1).ne').const_mul b
  have hgb : g (π / 3) = 0 := by
    simp only [g]
    rw [show π / 3 / 2 = π / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_three, div_self
      (by positivity), Real.log_one, mul_zero]
  have hga : π ≤ g t1 := by
    simp only [g]
    have h1 := hsin t1 ht1pos ht1le
    have h2 : 1 / 2 ≤ Real.cos (t1 / 2) := by
      have : Real.cos (π / 3) ≤ Real.cos (t1 / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at this; exact this
    have h3 : Real.sin t1 ≤ t1 := Real.sin_le ht1pos.le
    have h4 : t1 ≤ (1 / 2) * Real.exp (-(π / b)) := min_le_right _ _
    have h5 : Real.exp (π / b) ≤ Real.cos (t1 / 2) / Real.sin t1 := by
      rw [le_div_iff₀ h1]
      have : Real.exp (π / b) * Real.exp (-(π / b)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (π / b), Real.exp_pos (-(π / b))]
    have h6 := Real.log_le_log (Real.exp_pos _) h5
    rw [Real.log_exp] at h6
    have := mul_le_mul_of_nonneg_left h6 hb.le
    rw [mul_div_cancel₀ _ hb.ne'] at this
    exact this
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' ht1le hg ⟨by rw [hgb]; positivity, hga⟩
  exact ⟨t, by linarith [ht.1], ht.2, hgt⟩

/-- The point of the strict set: all six strict inequalities hold there. -/
lemma point_facts (a b : ℝ) (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ θs : Fin 3 → ℝ, (∀ i, θs i ∈ Set.Ioo 0 (2 * π)) ∧
      0 < chord (θs 0) (θs 1) ∧ 0 < chord (θs 0) (θs 2) ∧ 0 < chord (θs 1) (θs 2) ∧
      chord (θs 0) (θs 1) < chord (θs 0) (θs 2) ∧ chord (θs 0) (θs 1) < chord (θs 1) (θs 2) ∧
      chord (θs 1) (θs 2) ^ a < chord (θs 0) (θs 1) ^ a + chord (θs 0) (θs 2) ^ a ∧
      chord (θs 0) (θs 2) ^ a < chord (θs 0) (θs 1) ^ a + chord (θs 1) (θs 2) ^ a ∧
      ‖(chord (θs 0) (θs 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (chord (θs 0) (θs 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ < chord (θs 1) (θs 2) ^ a ∧
      ‖(chord (θs 0) (θs 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (chord (θs 1) (θs 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
          chord (θs 0) (θs 2) ^ a := by
  obtain ⟨t, ht0, ht3, htπ⟩ := good_t b hb
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let θs : Fin 3 → ℝ := ![π / 2 - t, π / 2 + t, 3 * π / 2]
  have q0 : θs 0 = π / 2 - t := rfl
  have q1 : θs 1 = π / 2 + t := rfl
  have q2 : θs 2 = 3 * π / 2 := rfl
  have hA : chord (θs 0) (θs 1) = 2 * Real.sin t := by
    rw [chord, q0, q1, show (π / 2 - t - (π / 2 + t)) / 2 = -t by ring, Real.sin_neg, abs_neg,
      abs_of_pos hsin]
  have hB : chord (θs 0) (θs 2) = 2 * Real.cos (t / 2) := by
    rw [chord, q0, q2, show (π / 2 - t - 3 * π / 2) / 2 = -(t / 2 + π / 2) by ring, Real.sin_neg,
      abs_neg, Real.sin_add_pi_div_two, abs_of_pos hcos]
  have hC : chord (θs 1) (θs 2) = 2 * Real.cos (t / 2) := by
    rw [chord, q1, q2, show (π / 2 + t - 3 * π / 2) / 2 = t / 2 - π / 2 by ring,
      Real.sin_sub_pi_div_two, abs_neg, abs_of_pos hcos]
  set A0 := 2 * Real.sin t
  set B0 := 2 * Real.cos (t / 2)
  have hA0 : 0 < A0 := by positivity
  have hratio : B0 / A0 = Real.cos (t / 2) / Real.sin t := by
    simp only [A0, B0]; field_simp
  have hAB : A0 < B0 := by
    have h1 : 0 < Real.log (B0 / A0) := by
      rw [hratio]
      by_contra h
      rw [not_lt] at h
      have := mul_nonpos_of_nonneg_of_nonpos hb.le h
      linarith
    have h2 : 1 < B0 / A0 := by
      by_contra h
      rw [not_lt] at h
      have := Real.log_nonpos (div_pos (by positivity) hA0).le h
      linarith
    rwa [one_lt_div hA0] at h2
  have hnorm := norm_cpow_sum a b A0 B0 ha hA0 hAB (by rw [hratio]; exact htπ)
  have hApow := Real.rpow_pos_of_pos hA0 a
  refine ⟨θs, ?_, ?_⟩
  · intro i
    fin_cases i
    · show θs 0 ∈ Set.Ioo 0 (2 * π)
      rw [q0]; constructor <;> linarith
    · show θs 1 ∈ Set.Ioo 0 (2 * π)
      rw [q1]; constructor <;> linarith
    · show θs 2 ∈ Set.Ioo 0 (2 * π)
      rw [q2]; constructor <;> linarith
  rw [hA, hB, hC, hnorm]
  refine ⟨hA0, by linarith, by linarith, hAB, hAB, by linarith, by linarith, by linarith,
    by linarith⟩

lemma strict_set (a b : ℝ) (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ D : Set (Fin 3 → ℝ), MeasurableSet D ∧ 0 < volume D ∧
      D ⊆ {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ∧
      ∀ θ ∈ D, ¬ Event ((a : ℂ) + (b : ℂ) * Complex.I) θ := by
  obtain ⟨θs, hbox, hA', hB', hC', f1, f2, f3, f4, f5, f6⟩ := point_facts a b ha hb
  -- continuity of the six quantities at θs
  have hc01 : Continuous fun θ : Fin 3 → ℝ => chord (θ 0) (θ 1) := by
    unfold chord; fun_prop
  have hc02 : Continuous fun θ : Fin 3 → ℝ => chord (θ 0) (θ 2) := by
    unfold chord; fun_prop
  have hc12 : Continuous fun θ : Fin 3 → ℝ => chord (θ 1) (θ 2) := by
    unfold chord; fun_prop
  have hslit : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.2 hx
  have hcpx : ∀ f g : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous g → 0 < f θs → 0 < g θs →
      ContinuousAt (fun θ => ‖(f θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (g θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖) θs := by
    intro f g hf hg hf0 hg0
    have h1 : ContinuousAt (fun θ => (f θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)) θs :=
      (Complex.continuous_ofReal.comp hf).continuousAt.cpow continuousAt_const (hslit _ hf0)
    have h2 : ContinuousAt (fun θ => (g θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)) θs :=
      (Complex.continuous_ofReal.comp hg).continuousAt.cpow continuousAt_const (hslit _ hg0)
    exact (h1.add h2).norm
  have hrp : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous fun θ => f θ ^ a := fun f hf =>
    hf.rpow_const fun _ => Or.inr (by linarith)
  have e1 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 1) < chord (θ 0) (θ 2) :=
    hc01.continuousAt.eventually_lt hc02.continuousAt f1
  have e2 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 1) < chord (θ 1) (θ 2) :=
    hc01.continuousAt.eventually_lt hc12.continuousAt f2
  have e3 : ∀ᶠ θ in nhds θs, chord (θ 1) (θ 2) ^ a <
      chord (θ 0) (θ 1) ^ a + chord (θ 0) (θ 2) ^ a :=
    (hrp _ hc12).continuousAt.eventually_lt ((hrp _ hc01).add (hrp _ hc02)).continuousAt f3
  have e4 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 2) ^ a <
      chord (θ 0) (θ 1) ^ a + chord (θ 1) (θ 2) ^ a :=
    (hrp _ hc02).continuousAt.eventually_lt ((hrp _ hc01).add (hrp _ hc12)).continuousAt f4
  have e5 : ∀ᶠ θ in nhds θs, ‖(chord (θ 0) (θ 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (chord (θ 0) (θ 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
      chord (θ 1) (θ 2) ^ a :=
    (hcpx _ _ hc01 hc02 hA' hB').eventually_lt (hrp _ hc12).continuousAt f5
  have e6 : ∀ᶠ θ in nhds θs, ‖(chord (θ 0) (θ 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (chord (θ 1) (θ 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
      chord (θ 0) (θ 2) ^ a :=
    (hcpx _ _ hc01 hc12 hA' hC').eventually_lt (hrp _ hc02).continuousAt f6
  have e7 : ∀ᶠ θ in nhds θs, ∀ i, θ i ∈ Set.Ioo 0 (2 * π) := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (isOpen_Ioo.mem_nhds (hbox i))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  refine ⟨Metric.ball θs ε, measurableSet_ball, Metric.measure_ball_pos _ _ hε, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hball θ hθ
    refine ⟨fun i => Set.Ioo_subset_Ico_self (h7 i), ?_⟩
    unfold Event
    dsimp only
    split_ifs with hx hy
    · exact (holds_real_iff a _ _ _ (chord_nonneg _ _) (chord_nonneg _ _)
        (chord_nonneg _ _)).2 h3.le
    · exact (holds_real_iff a _ _ _ (chord_nonneg _ _) (chord_nonneg _ _)
        (chord_nonneg _ _)).2 h4.le
    · exact absurd h1.le hy
  · intro θ hθ hE
    obtain ⟨h1, h2, -, -, h5, h6, -⟩ := hball θ hθ
    unfold Event at hE
    dsimp only at hE
    split_ifs at hE with hx hy
    · rw [holds_cpx_iff a b _ _ _ ha (chord_nonneg _ _)] at hE
      linarith
    · rw [holds_cpx_iff a b _ _ _ ha (chord_nonneg _ _)] at hE
      linarith
    · exact hy h1.le

end OMA.P_mo_470136

open OMA.P_mo_470136 in
theorem OMA.solution : type_of% @OMA.S_mo_470136.main := by
  intro a b ha hb
  obtain ⟨D, hDm, hDpos, hDR, hDE⟩ := strict_set a b ha hb
  set E := {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
    OMA.S_mo_470136.Event ((a : ℂ) + (b : ℂ) * Complex.I) θ} with hE
  set R := {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
    OMA.S_mo_470136.Event (a : ℂ) θ} with hR
  have hER : E ⊆ R := fun θ h => ⟨h.1, event_mono a b ha θ h.2⟩
  have hdisj : Disjoint E D := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    exact hDE θ h2 h1.2
  have h1 : MeasureTheory.volume E + MeasureTheory.volume D ≤ MeasureTheory.volume R := by
    rw [← MeasureTheory.measure_union hdisj hDm]
    exact MeasureTheory.measure_mono (Set.union_subset hER hDR)
  have h2 := real_formula a ha
  have hEfin : MeasureTheory.volume E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((MeasureTheory.measure_mono hER).trans h2)
  have hlt : MeasureTheory.volume E < ENNReal.ofReal ((2 * Real.pi) ^ 3 / a ^ 2) :=
    calc MeasureTheory.volume E < MeasureTheory.volume E + MeasureTheory.volume D :=
          ENNReal.lt_add_right hEfin hDpos.ne'
      _ ≤ _ := h1
      _ ≤ _ := h2
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
  unfold OMA.S_mo_470136.prob
  rw [div_lt_iff₀ hpi]
  have := ENNReal.toReal_lt_of_lt_ofReal hlt
  calc _ < (2 * Real.pi) ^ 3 / a ^ 2 := this
    _ = 1 / a ^ 2 * (2 * Real.pi) ^ 3 := by ring
