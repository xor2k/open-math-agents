import OMAStatements.S_mo_431839
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_431839

private theorem angleLaw_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2 * Real.pi) :
    angleLaw (Ico a b) = ENNReal.ofReal ((b - a) / (2 * Real.pi)) := by
  rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico ha hb), Real.volume_Ico, ← ENNReal.ofReal_mul]
  · congr 1
    ring
  · positivity

private instance : IsProbabilityMeasure angleLaw where
  measure_univ := by
    rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul]
    · rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
    · positivity

private theorem square_measurable (r : ℝ) : MeasurableSet (square r) :=
  (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
    (measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const)

private theorem measurable_move {α : Type*} [MeasurableSpace α] {p : α → Point}
    {θ : α → ℝ} {b : α → Bool} (hp : Measurable p) (hθ : Measurable θ)
    (hb : Measurable b) : Measurable (fun x => move (p x) (θ x) (b x)) := by
  have hs : Measurable (fun x => if b x then (1 : ℝ) else -1) :=
    measurable_const.ite (hb (measurableSet_singleton true)) measurable_const
  exact (hp.fst.add (hs.mul (Real.continuous_cos.measurable.comp hθ))).prodMk
    (hp.snd.add (hs.mul (Real.continuous_sin.measurable.comp hθ)))

private theorem int_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h x).1] using (h x).2)

private def rad (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

private theorem rad_lt {r : ℝ} {p : Point} (hp : p ∈ square r) : rad p < r * r / 2 := by
  obtain ⟨hx, hy⟩ := hp
  have habs : |r / 2| = r / 2 := abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hx)
  have hx' := sq_lt_sq.mpr (habs.symm ▸ hx)
  have hy' := sq_lt_sq.mpr (habs.symm ▸ hy)
  unfold rad
  linarith

private noncomputable def c (r : ℝ) : ℝ := 1 / (16 * (r + 1))

private theorem c_pos {r : ℝ} (hr : 2 ≤ r) : 0 < c r := by
  unfold c
  positivity

private theorem c_lt {r : ℝ} (hr : 2 ≤ r) : c r < 1 := by
  unfold c
  apply (div_lt_iff₀ (by positivity)).2
  linarith

/-- Center the angle interval at a direction orthogonal to the current radius. -/
private theorem near_perpendicular {r : ℝ} (hr : 2 ≤ r) {p : Point} (hp : p ∈ square r) :
    ∃ a b : ℝ, angleLaw (Ico a b) = ENNReal.ofReal (c r) ∧
      ∀ θ ∈ Ico a b, ∀ s, rad p + 1 / 2 ≤ rad (move p θ s) := by
  let d : ℝ → ℝ := fun θ => p.1 * Real.cos θ + p.2 * Real.sin θ
  have hd : Continuous d := by
    dsimp [d]
    fun_prop
  have hpi := Real.pi_pos
  have hl : d (Real.pi / 2) = p.2 := by simp [d]
  have hu : d (Real.pi / 2 + Real.pi) = -p.2 := by
    simp [d, Real.cos_add_pi, Real.sin_add_pi]
  obtain ⟨a, ha, hz⟩ : ∃ a ∈ Icc (Real.pi / 2) (Real.pi / 2 + Real.pi), d a = 0 := by
    have hab : Real.pi / 2 ≤ Real.pi / 2 + Real.pi := by linarith
    by_cases h : p.2 ≤ 0
    · exact intermediate_value_Icc hab hd.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' hab hd.continuousOn ⟨by linarith, by linarith⟩
  let ε := Real.pi * c r
  have hε : 0 < ε := mul_pos hpi (c_pos hr)
  have hc : c r ≤ 1 / 2 := by
    unfold c
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hε' : ε ≤ Real.pi / 2 := by
    dsimp [ε]
    nlinarith
  refine ⟨a - ε, a + ε, ?_, ?_⟩
  · rw [angleLaw_Ico (by linarith [ha.1]) (by linarith [ha.2])]
    congr 1
    dsimp [ε]
    field_simp
    ring
  intro θ hθ s
  have habs : |θ - a| ≤ ε := (abs_le).2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos := (Real.abs_cos_sub_cos_le θ a).trans habs
  have hsin := (Real.abs_sin_sub_sin_le θ a).trans habs
  have hdot : |d θ| ≤ 1 / 4 := calc
    |d θ| = |d θ - d a| := by rw [hz, sub_zero]
    _ = |p.1 * (Real.cos θ - Real.cos a) + p.2 * (Real.sin θ - Real.sin a)| := by
      congr 1
      dsimp [d]
      ring
    _ ≤ |p.1 * (Real.cos θ - Real.cos a)| + |p.2 * (Real.sin θ - Real.sin a)| :=
      abs_add_le _ _
    _ ≤ r * ε := by
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul hp.1.le hcos (abs_nonneg _) (by positivity : 0 ≤ r / 2)
      have h₂ := mul_le_mul hp.2.le hsin (abs_nonneg _) (by positivity : 0 ≤ r / 2)
      linarith
    _ ≤ 1 / 4 := by
      dsimp [ε, c]
      rw [mul_one_div, ← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr Real.pi_lt_four.le)]
  have htrig := Real.sin_sq_add_cos_sq θ
  have hdot' := abs_le.mp hdot
  unfold d at hdot'
  cases s <;> simp only [move, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul, rad] <;> nlinarith [hdot'.1, hdot'.2]

private noncomputable def reward (r : ℝ) : Point → ℝ :=
  (square r).indicator (fun _ => 1)

private noncomputable def kernel (r : ℝ) (f : Point → ℝ) : Point → ℝ :=
  (square r).indicator (fun p => ∫ θ, max (f (move p θ true)) (f (move p θ false)) ∂angleLaw)

private theorem bellman_eq (r : ℝ) (f : Point → ℝ) (p : Point) :
    bellman r f p = reward r p + kernel r f p := by
  by_cases hp : p ∈ square r <;> simp [bellman, reward, kernel, hp]

private theorem max_measurable {α : Type*} [MeasurableSpace α] {f : Point → ℝ}
    (hf : Measurable f) {p : α → Point} (hp : Measurable p) {θ : α → ℝ} (hθ : Measurable θ) :
    Measurable (fun x => max (f (move (p x) (θ x) true)) (f (move (p x) (θ x) false))) :=
  (hf.comp (measurable_move hp hθ measurable_const)).max
    (hf.comp (measurable_move hp hθ measurable_const))

private theorem reward_measurable (r : ℝ) : Measurable (reward r) :=
  measurable_const.indicator (square_measurable r)

private theorem kernel_measurable {r : ℝ} {f : Point → ℝ} (hf : Measurable f) :
    Measurable (kernel r f) :=
  ((max_measurable hf measurable_fst measurable_snd).stronglyMeasurable.integral_prod_right').measurable.indicator
    (square_measurable r)

private theorem reward_bounds (r : ℝ) (p : Point) : 0 ≤ reward r p ∧ reward r p ≤ 1 := by
  by_cases hp : p ∈ square r <;> simp [reward, hp]

private def BoundedNonneg (f : Point → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ p, 0 ≤ f p ∧ f p ≤ C

private theorem max_integrable {f : Point → ℝ} (hf : BoundedNonneg f) (p : Point) :
    Integrable (fun θ => max (f (move p θ true)) (f (move p θ false))) angleLaw := by
  obtain ⟨hm, C, hC⟩ := hf
  exact int_bounded (max_measurable hm measurable_const measurable_id)
    (fun θ => ⟨(hC (move p θ true)).1.trans (le_max_left _ _),
      max_le (hC (move p θ true)).2 (hC (move p θ false)).2⟩)

private theorem kernel_bounds {r C : ℝ} {f : Point → ℝ} (hf : Measurable f)
    (hC : ∀ p, 0 ≤ f p ∧ f p ≤ C) (p : Point) :
    0 ≤ kernel r f p ∧ kernel r f p ≤ C := by
  by_cases hp : p ∈ square r
  · rw [kernel, indicator_of_mem hp]
    exact ⟨integral_nonneg (fun θ => (hC (move p θ true)).1.trans (le_max_left _ _)),
      calc
        _ ≤ ∫ _ : ℝ, C ∂angleLaw := integral_mono (max_integrable ⟨hf, C, hC⟩ p)
          (integrable_const _) (fun θ => max_le (hC (move p θ true)).2 (hC (move p θ false)).2)
        _ = C := by simp⟩
  · rw [kernel, indicator_of_notMem hp]
    exact ⟨le_rfl, (hC p).1.trans (hC p).2⟩

private theorem kernel_mono {r : ℝ} {f g : Point → ℝ} (hf : BoundedNonneg f)
    (hg : BoundedNonneg g) (h : ∀ p, f p ≤ g p) (p : Point) :
    kernel r f p ≤ kernel r g p := by
  by_cases hp : p ∈ square r
  · simp only [kernel, indicator_of_mem hp]
    exact integral_mono (max_integrable hf p) (max_integrable hg p)
      (fun θ => max_le_max (h _) (h _))
  · simp [kernel, hp]

private theorem kernel_scale_le {r A : ℝ} {f g : Point → ℝ} (hf : BoundedNonneg f)
    (hg : BoundedNonneg g) (hA : 0 ≤ A) (h : ∀ p, f p ≤ A * g p) (p : Point) :
    kernel r f p ≤ A * kernel r g p := by
  by_cases hp : p ∈ square r
  · simp only [kernel, indicator_of_mem hp]
    rw [← integral_const_mul]
    exact integral_mono (max_integrable hf p) ((max_integrable hg p).const_mul _)
      (fun θ => max_le ((h _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA))
        ((h _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)))
  · simp [kernel, hp]

private theorem kernel_add_le {r A : ℝ} {f g u : Point → ℝ}
    (hf : BoundedNonneg f) (hg : BoundedNonneg g) (hu : BoundedNonneg u)
    (hA : 0 ≤ A) (h : ∀ p, f p ≤ g p + A * u p) (p : Point) :
    kernel r f p ≤ kernel r g p + A * kernel r u p := by
  by_cases hp : p ∈ square r
  · simp only [kernel, indicator_of_mem hp]
    rw [← integral_const_mul,
      ← integral_add (max_integrable hg p) ((max_integrable hu p).const_mul _)]
    apply integral_mono (max_integrable hf p) ((max_integrable hg p).add ((max_integrable hu p).const_mul _))
    intro θ
    exact max_le
      ((h _).trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)))
      ((h _).trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)))
  · simp [kernel, hp]

/-- Iterating the transition operator on the indicator of the square bounds survival. -/
private noncomputable def retention (r : ℝ) : ℕ → Point → ℝ
  | 0 => reward r
  | n + 1 => kernel r (retention r n)

private theorem retention_bounds (r : ℝ) (n : ℕ) :
    Measurable (retention r n) ∧ ∀ p, 0 ≤ retention r n p ∧ retention r n p ≤ 1 := by
  induction n with
  | zero => exact ⟨reward_measurable r, reward_bounds r⟩
  | succ n ih =>
    exact ⟨kernel_measurable ih.1, kernel_bounds ih.1 ih.2⟩

private theorem retention_bounded (r : ℝ) (n : ℕ) : BoundedNonneg (retention r n) :=
  ⟨(retention_bounds r n).1, 1, (retention_bounds r n).2⟩

/-- If `n` radial gains suffice to exit, survival loses at least the probability of
getting a qualifying direction on every step. -/
private theorem retention_rad {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point)
    (h : r * r / 2 ≤ rad p + (n : ℝ) / 2) :
    retention r n p ≤ 1 - c r ^ n := by
  induction n generalizing p with
  | zero =>
    have hp : p ∉ square r := fun hp => by linarith [rad_lt hp]
    simp [retention, reward, hp]
  | succ n ih =>
    by_cases hp : p ∈ square r
    · obtain ⟨a, b, hμ, hab⟩ := near_perpendicular hr hp
      let g : ℝ → ℝ := (Ico a b).indicator (fun _ => c r ^ n)
      have hgI : Integrable g angleLaw := (integrable_const _).indicator measurableSet_Ico
      have hg : ∫ θ, g θ ∂angleLaw = c r ^ n * c r := by
        dsimp only [g]
        rw [integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def, hμ,
          ENNReal.toReal_ofReal (c_pos hr).le, smul_eq_mul, mul_comm]
      have hone : (∫ _ : ℝ, (1 : ℝ) ∂angleLaw) = 1 := by simp
      rw [retention, kernel, indicator_of_mem hp, pow_succ, ← hg, ← hone,
        ← integral_sub (integrable_const _) hgI]
      apply integral_mono (max_integrable (retention_bounded r n) p) ((integrable_const _).sub hgI)
      intro θ
      change max (retention r n (move p θ true)) (retention r n (move p θ false)) ≤ 1 - g θ
      by_cases hθ : θ ∈ Ico a b
      · dsimp only [g]
        rw [indicator_of_mem hθ]
        apply max_le <;> apply ih <;> push_cast at h <;> linarith [hab θ hθ true, hab θ hθ false]
      · dsimp only [g]
        rw [indicator_of_notMem hθ, sub_zero]
        exact max_le ((retention_bounds r n).2 _).2 ((retention_bounds r n).2 _).2
    · rw [retention, kernel, indicator_of_notMem hp]
      exact sub_nonneg.mpr (pow_le_one₀ (c_pos hr).le (c_lt hr).le)

private theorem length_pos (r : ℝ) : 0 < blockLength r := by
  unfold blockLength
  omega

private theorem chance_pos {r : ℝ} (hr : 2 ≤ r) : 0 < blockChance r :=
  pow_pos (c_pos hr) _

private theorem chance_le_one {r : ℝ} (hr : 2 ≤ r) : blockChance r ≤ 1 :=
  pow_le_one₀ (c_pos hr).le (c_lt hr).le

private theorem retention_block {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    retention r (blockLength r) p ≤ 1 - blockChance r := by
  apply retention_rad hr
  have hc := Nat.le_ceil (r * r)
  have hrad : 0 ≤ rad p := by unfold rad; positivity
  unfold blockLength
  push_cast
  linarith

private theorem retention_add {r A : ℝ} (hA : 0 ≤ A) (m : ℕ)
    (hm : ∀ p, retention r m p ≤ A) (n : ℕ) (p : Point) :
    retention r (n + m) p ≤ A * retention r n p := by
  induction n generalizing p with
  | zero =>
    rw [Nat.zero_add, retention]
    by_cases hp : p ∈ square r
    · simpa [reward, hp] using hm p
    · have hzero : retention r m p = 0 := by
        cases m <;> simp [retention, reward, kernel, hp]
      simp [reward, hp, hzero]
  | succ n ih =>
    rw [Nat.succ_add, retention, retention]
    exact kernel_scale_le (retention_bounded r _) (retention_bounded r _) hA ih p

private theorem retention_geometric {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    retention r n p ≤ (1 - blockChance r) ^ (n / blockLength r) := by
  let L := blockLength r
  let q := 1 - blockChance r
  have hq : 0 ≤ q := sub_nonneg.mpr (chance_le_one hr)
  have haux (k j : ℕ) : retention r (j + L * k) p ≤ q ^ k := by
    induction k with
    | zero => simpa using ((retention_bounds r j).2 p).2
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ']
      exact (retention_add hq L (retention_block hr) _ _).trans
        (mul_le_mul_of_nonneg_left ih hq)
  have hn := haux (n / L) (n % L)
  rwa [Nat.mod_add_div] at hn

private theorem iterate_bounds (r : ℝ) (n : ℕ) :
    Measurable (iterate r n) ∧ ∀ p, 0 ≤ iterate r n p ∧ iterate r n p ≤ n := by
  induction n with
  | zero => exact ⟨measurable_const, by simp [iterate]⟩
  | succ n ih =>
    have he : iterate r (n + 1) = reward r + kernel r (iterate r n) :=
      funext (bellman_eq r (iterate r n))
    rw [he]
    refine ⟨(reward_measurable r).add (kernel_measurable ih.1), fun p => ?_⟩
    change 0 ≤ reward r p + kernel r (iterate r n) p ∧
      reward r p + kernel r (iterate r n) p ≤ (n + 1 : ℕ)
    have h := kernel_bounds (r := r) ih.1 ih.2 p
    have h' := reward_bounds r p
    push_cast
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]

private theorem iterate_bounded (r : ℝ) (n : ℕ) : BoundedNonneg (iterate r n) :=
  ⟨(iterate_bounds r n).1, n, (iterate_bounds r n).2⟩

private theorem iterate_outside {r : ℝ} {p : Point} (hp : p ∉ square r) (n : ℕ) :
    iterate r n p = 0 := by
  cases n <;> simp [iterate, bellman, hp]

/-- A bound on the extra terminal reward is discounted by survival through the initial horizon. -/
private theorem iterate_le_shift {r A : ℝ} (hA : 0 ≤ A) (m : ℕ)
    (hm : ∀ p, iterate r m p ≤ A) (n : ℕ) (p : Point) :
    iterate r (n + m) p ≤ iterate r n p + A * retention r n p := by
  induction n generalizing p with
  | zero =>
    rw [Nat.zero_add, iterate, retention, zero_add]
    by_cases hp : p ∈ square r
    · simpa [reward, hp] using hm p
    · simp [reward, hp, iterate_outside hp]
  | succ n ih =>
    rw [Nat.succ_add, iterate, iterate, bellman_eq, bellman_eq, retention]
    have h := kernel_add_le (r := r) (iterate_bounded r (n + m)) (iterate_bounded r n)
      (retention_bounded r n) hA ih p
    linarith

private noncomputable def cap (r : ℝ) : ℝ := (blockLength r : ℝ) / blockChance r

private theorem cap_nonneg {r : ℝ} (hr : 2 ≤ r) : 0 ≤ cap r := by
  unfold cap
  exact div_nonneg (Nat.cast_nonneg _) (chance_pos hr).le

private theorem cap_identity {r : ℝ} (hr : 2 ≤ r) :
    (blockLength r : ℝ) + cap r * (1 - blockChance r) = cap r := by
  have hh : cap r * blockChance r = blockLength r := by
    exact div_mul_cancel₀ _ (chance_pos hr).ne'
  linarith

private theorem iterate_cap {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    iterate r n p ≤ cap r := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hC := cap_nonneg hr
    by_cases h : blockLength r ≤ n
    · let m := n - blockLength r
      have hm : m < n := by have := length_pos r; omega
      have hn : blockLength r + m = n := by omega
      calc
        iterate r n p = iterate r (blockLength r + m) p := by rw [hn]
        _ ≤ iterate r (blockLength r) p + cap r * retention r (blockLength r) p :=
          iterate_le_shift hC m (ih m hm) _ p
        _ ≤ (blockLength r : ℝ) + cap r * (1 - blockChance r) :=
          add_le_add ((iterate_bounds r _).2 p).2
            (mul_le_mul_of_nonneg_left (retention_block hr p) hC)
        _ = cap r := cap_identity hr
    · have hL : (n : ℝ) ≤ blockLength r := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
      exact ((iterate_bounds r n).2 p).2.trans (hL.trans (by
        have hn := mul_nonneg hC (sub_nonneg.mpr (chance_le_one hr))
        linarith [cap_identity hr]))

private theorem value_measurable (r : ℝ) : Measurable (value r) :=
  Measurable.iSup fun n => (iterate_bounds r n).1

private theorem iterate_le_value {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    iterate r n p ≤ value r p :=
  le_csSup ⟨cap r, by rintro _ ⟨m, rfl⟩; exact iterate_cap hr m p⟩ ⟨n, rfl⟩

private theorem value_bounds {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    0 ≤ value r p ∧ value r p ≤ cap r :=
  ⟨iterate_le_value hr 0 p,
    csSup_le (range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact iterate_cap hr m p)⟩

private theorem value_outside {r : ℝ} {p : Point} (hp : p ∉ square r) :
    value r p = 0 := by
  simp [value, iterate_outside hp, range_const]

private theorem value_le_shift {r : ℝ} (hr : 2 ≤ r) (n : ℕ) (p : Point) :
    value r p ≤ iterate r n p + cap r * retention r n p := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨m, rfl⟩
  have hmono : Monotone (fun k => iterate r k p) := by
    apply monotone_nat_of_le_succ
    have hstep (k : ℕ) : ∀ x, iterate r k x ≤ iterate r (k + 1) x := by
      induction k with
      | zero => exact fun x => ((iterate_bounds r 1).2 x).1
      | succ k ih =>
        intro x
        rw [iterate, iterate, bellman_eq, bellman_eq]
        exact add_le_add_right (kernel_mono (iterate_bounded r k) (iterate_bounded r (k + 1)) ih x) _
    exact fun k => hstep k p
  exact (hmono (show m ≤ n + m by omega)).trans
    (iterate_le_shift (cap_nonneg hr) m (iterate_cap hr m) n p)

private theorem error_bound {r : ℝ} (hr : 2 ≤ r) (p : Point) (n : ℕ) :
    0 ≤ value r p - iterate r n p ∧
    value r p - iterate r n p ≤ cap r * (1 - blockChance r) ^ (n / blockLength r) :=
  ⟨sub_nonneg.mpr (iterate_le_value hr n p),
    (sub_le_iff_le_add'.2 (value_le_shift hr n p)).trans
      (mul_le_mul_of_nonneg_left (retention_geometric hr n p) (cap_nonneg hr))⟩

private theorem geometric_tendsto {r : ℝ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => cap r * (1 - blockChance r) ^ (n / blockLength r)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => n / blockLength r) atTop atTop :=
    map_div_atTop_eq_nat _ (length_pos r) |>.le
  have h₂ : Tendsto (fun k : ℕ => (1 - blockChance r) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (chance_le_one hr))
      (by linarith [chance_pos hr])
  simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul (h₂.comp h₁)

private theorem value_fixed {r : ℝ} (hr : 2 ≤ r) (p : Point) :
    value r p = bellman r (value r) p := by
  have hv : BoundedNonneg (value r) := ⟨value_measurable r, cap r, value_bounds hr⟩
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨m, rfl⟩
    change iterate r m p ≤ bellman r (value r) p
    cases m with
    | zero =>
      rw [iterate, bellman_eq]
      exact add_nonneg (reward_bounds r p).1 (kernel_bounds hv.1 (value_bounds hr) p).1
    | succ m =>
      rw [iterate, bellman_eq, bellman_eq]
      exact add_le_add_right (kernel_mono (iterate_bounded r m) hv (iterate_le_value hr m) p) _
  · have h (n : ℕ) : bellman r (value r) p ≤ value r p +
        cap r * (1 - blockChance r) ^ ((n + 1) / blockLength r) := by
      have hi := kernel_add_le (r := r) hv (iterate_bounded r n) (retention_bounded r n)
        (cap_nonneg hr) (value_le_shift hr n) p
      rw [bellman_eq]
      calc
        _ ≤ iterate r (n + 1) p + cap r * retention r (n + 1) p := by
          rw [iterate, bellman_eq, retention]
          linarith
        _ ≤ _ := add_le_add (iterate_le_value hr _ _)
          (mul_le_mul_of_nonneg_left (retention_geometric hr _ _) (cap_nonneg hr))
    have ht := (geometric_tendsto hr).comp (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun n : ℕ => value r p +
        cap r * (1 - blockChance r) ^ ((n + 1) / blockLength r)) atTop (𝓝 (value r p)) := by
      simpa only [Function.comp_apply, add_zero] using tendsto_const_nhds.add ht
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' (Eventually.of_forall h)

private theorem choose_measurable {α : Type*} [MeasurableSpace α] (r : ℝ)
    {p : α → Point} {θ : α → ℝ} (hp : Measurable p) (hθ : Measurable θ) :
    Measurable (fun x => chooseSign r (p x) (θ x)) :=
  measurable_const.ite
    (measurableSet_le ((value_measurable r).comp (measurable_move hp hθ measurable_const))
      ((value_measurable r).comp (measurable_move hp hθ measurable_const)))
    measurable_const

private theorem choose_max (r : ℝ) (p : Point) (θ : ℝ) :
    value r (move p θ (chooseSign r p θ)) =
      max (value r (move p θ true)) (value r (move p θ false)) := by
  by_cases h : value r (move p θ false) ≤ value r (move p θ true)
  · simp [chooseSign, h]
  · simp [chooseSign, h, max_eq_right (le_of_not_ge h)]

private theorem prefix_measurable (t : ℕ) :
    Measurable (fun (h : Fin (t + 1) → ℝ) (i : Fin t) => h i.castSucc) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)

private noncomputable def replay (r : ℝ) (t : ℕ) : (Fin t → ℝ) → Point :=
  Nat.rec (motive := fun k => (Fin k → ℝ) → Point)
    (fun _ => (0, 0))
    (fun k past angles =>
      let p := past (fun i => angles i.castSucc)
      let θ := angles (Fin.last k)
      move p θ (chooseSign r p θ)) t

private theorem optimal_replay (r : ℝ) (t : ℕ) (h : Fin (t + 1) → ℝ) :
    optimal r t h = chooseSign r (replay r t (fun i => h i.castSucc)) (h (Fin.last t)) := rfl

private theorem replay_measurable (r : ℝ) (t : ℕ) : Measurable (replay r t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hp := ih.comp (prefix_measurable t)
    have hθ : Measurable (fun h : Fin (t + 1) → ℝ => h (Fin.last t)) :=
      measurable_pi_apply _
    exact measurable_move hp hθ (choose_measurable r hp hθ)

private theorem optimal_admissible (r : ℝ) : Admissible (optimal r) := by
  intro t
  exact choose_measurable r ((replay_measurable r t).comp (prefix_measurable t))
    (measurable_pi_apply _)

private theorem position_replay (r : ℝ) (t : ℕ) :
    position (0, 0) (optimal r) t = replay r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext h
    rw [position, ih, optimal_replay]
    rfl

private def Greedy (r : ℝ) (p : Point) (policy : Policy) : Prop :=
  ∀ (t : ℕ) (h : Fin (t + 1) → ℝ),
    policy t h = chooseSign r (position p policy t (fun i => h i.castSucc)) (h (Fin.last t))

private theorem optimal_greedy (r : ℝ) : Greedy r (0, 0) (optimal r) := by
  intro t h
  rw [position_replay, optimal_replay]

private theorem position_measurable {policy : Policy} (hpol : Admissible policy)
    (p : Point) (t : ℕ) : Measurable (position p policy t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact measurable_move (ih.comp (prefix_measurable t)) (measurable_pi_apply _) (hpol t)

private theorem survives_last {r : ℝ} {p : Point} {policy : Policy} {t : ℕ}
    {h : Fin t → ℝ} (hh : h ∈ survives r p policy t) :
    position p policy t h ∈ square r :=
  hh (Fin.last t)

private theorem survives_zero (r : ℝ) (p : Point) (policy : Policy) (h : Fin 0 → ℝ) :
    h ∈ survives r p policy 0 ↔ p ∈ square r := by
  refine ⟨survives_last, ?_⟩
  intro hp j
  fin_cases j
  exact hp

private theorem survives_succ (r : ℝ) (p : Point) (policy : Policy) (t : ℕ)
    (h : Fin (t + 1) → ℝ) :
    h ∈ survives r p policy (t + 1) ↔
      (fun i => h i.castSucc) ∈ survives r p policy t ∧
        position p policy (t + 1) h ∈ square r := by
  refine ⟨fun hh => ⟨fun j => hh j.castSucc, survives_last hh⟩, ?_⟩
  rintro ⟨hh, hp⟩ j
  exact Fin.lastCases hp (fun i => hh i) j

private theorem survives_measurable (r : ℝ) (p : Point) {policy : Policy}
    (hpol : Admissible policy) (t : ℕ) : MeasurableSet (survives r p policy t) := by
  induction t with
  | zero =>
    have he : survives r p policy 0 = {h | p ∈ square r} :=
      Set.ext (survives_zero r p policy)
    rw [he]
    exact MeasurableSet.const _
  | succ t ih =>
    have he : survives r p policy (t + 1) =
        (fun (h : Fin (t + 1) → ℝ) (i : Fin t) => h i.castSucc) ⁻¹' survives r p policy t ∩
          position p policy (t + 1) ⁻¹' square r :=
      Set.ext (survives_succ r p policy t)
    rw [he]
    exact (ih.preimage (prefix_measurable t)).inter
      ((square_measurable r).preimage (position_measurable hpol p _))

private noncomputable def history (t : ℕ) : Measure (Fin t → ℝ) :=
  Measure.pi (fun _ => angleLaw)

private instance (t : ℕ) : IsProbabilityMeasure (history t) :=
  Measure.pi.instIsProbabilityMeasure _

private def historyEquiv (t : ℕ) : (ℝ × (Fin t → ℝ)) ≃ᵐ (Fin (t + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last t)).symm

private theorem historyEquiv_apply (t : ℕ) (x : ℝ × (Fin t → ℝ)) :
    historyEquiv t x = Fin.snoc x.2 x.1 := by
  simp [historyEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_last']

private theorem historyEquiv_preserving (t : ℕ) :
    MeasurePreserving (historyEquiv t) (angleLaw.prod (history t)) (history (t + 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ => angleLaw) (Fin.last t)).symm

private theorem integral_history_succ {t : ℕ} (f : (Fin (t + 1) → ℝ) → ℝ)
    (hf : Integrable f (history (t + 1))) :
    (∫ h, f h ∂history (t + 1)) = ∫ h, (∫ θ, f (Fin.snoc h θ) ∂angleLaw) ∂history t := by
  have he := historyEquiv_preserving t
  have hi := (he.integrable_comp_emb (historyEquiv t).measurableEmbedding).mpr hf
  calc
    _ = ∫ x, (f ∘ historyEquiv t) x ∂angleLaw.prod (history t) := (he.integral_comp' f).symm
    _ = _ := by
      rw [integral_prod_symm _ hi]
      simp only [Function.comp_apply, historyEquiv_apply]

private noncomputable def tail (r : ℝ) (p : Point) (policy : Policy) (t : ℕ) : ℝ :=
  (history t).real (survives r p policy t)

private noncomputable def future (r : ℝ) (p : Point) (policy : Policy) (t : ℕ) :
    (Fin t → ℝ) → ℝ :=
  (survives r p policy t).indicator (fun h => value r (position p policy t h))

private noncomputable def residual (r : ℝ) (p : Point) (policy : Policy) (t : ℕ) : ℝ :=
  ∫ h, future r p policy t h ∂history t

private theorem future_measurable {r : ℝ} {p : Point} {policy : Policy}
    (hpol : Admissible policy) (t : ℕ) : Measurable (future r p policy t) :=
  ((value_measurable r).comp (position_measurable hpol p t)).indicator
    (survives_measurable r p hpol t)

private theorem future_bounds {r : ℝ} (hr : 2 ≤ r) {p : Point} {policy : Policy}
    {t : ℕ} (h : Fin t → ℝ) :
    0 ≤ future r p policy t h ∧ future r p policy t h ≤ cap r := by
  by_cases hh : h ∈ survives r p policy t
  · simpa [future, hh] using value_bounds hr (position p policy t h)
  · simp [future, hh, cap_nonneg hr]

private theorem future_succ (r : ℝ) (p : Point) (policy : Policy) (t : ℕ)
    (h : Fin t → ℝ) (θ : ℝ) :
    future r p policy (t + 1) (Fin.snoc h θ) =
      (survives r p policy t).indicator
        (fun h => value r (move (position p policy t h) θ (policy t (Fin.snoc h θ)))) h := by
  classical
  have hpfx : (fun i : Fin t => (@Fin.snoc t (fun _ => ℝ) h θ) i.castSucc) = h := by
    funext i
    exact @Fin.snoc_castSucc t (fun _ => ℝ) θ h i
  have hpos : position p policy (t + 1) (Fin.snoc h θ) =
      move (position p policy t h) θ (policy t (Fin.snoc h θ)) := by
    rw [position, hpfx, Fin.snoc_last]
  have hs := survives_succ r p policy t (Fin.snoc h θ)
  rw [hpfx, hpos] at hs
  by_cases hh : h ∈ survives r p policy t
  · by_cases hm : move (position p policy t h) θ (policy t (Fin.snoc h θ)) ∈ square r
    · simp [future, hs.mpr ⟨hh, hm⟩, hpos, hh]
    · have hnot : Fin.snoc h θ ∉ survives r p policy (t + 1) := fun h' => hm (hs.mp h').2
      simp [future, hnot, hh, value_outside hm]
  · have hnot : Fin.snoc h θ ∉ survives r p policy (t + 1) := fun h' => hh (hs.mp h').1
    simp [future, hnot, hh]

private theorem residual_bounds {r : ℝ} (hr : 2 ≤ r) {p : Point} {policy : Policy}
    (hpol : Admissible policy) (t : ℕ) :
    0 ≤ residual r p policy t ∧ residual r p policy t ≤ cap r * tail r p policy t := by
  constructor
  · exact integral_nonneg (fun h => (future_bounds hr h).1)
  · let S := survives r p policy t
    have hS := survives_measurable r p hpol t
    have hi : Integrable (future r p policy t) (history t) :=
      int_bounded (future_measurable hpol t) (future_bounds hr)
    calc
      residual r p policy t ≤ ∫ h, S.indicator (fun _ => cap r) h ∂history t := by
        apply integral_mono hi ((integrable_const _).indicator hS)
        intro h
        by_cases hh : h ∈ S
        · rw [indicator_of_mem hh]
          exact (future_bounds hr h).2
        · simp [future, show h ∉ survives r p policy t from hh]
      _ = cap r * tail r p policy t := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
        rfl

/-- The survival reward plus the expected continuation is bounded by the current continuation.
A policy selecting a maximizing sign attains equality. -/
private theorem payoff_step {r : ℝ} (hr : 2 ≤ r) {p : Point} {policy : Policy}
    (hpol : Admissible policy) (t : ℕ) :
    (tail r p policy t + residual r p policy (t + 1) ≤ residual r p policy t) ∧
      (Greedy r p policy →
        tail r p policy t + residual r p policy (t + 1) = residual r p policy t) := by
  let S := survives r p policy t
  let R : (Fin t → ℝ) → ℝ := S.indicator 1
  let N := future r p policy (t + 1)
  let B : (Fin t → ℝ) → ℝ := fun h => ∫ θ, N (Fin.snoc h θ) ∂angleLaw
  have hS : MeasurableSet S := survives_measurable r p hpol t
  have hR : Integrable R (history t) := (integrable_const _).indicator hS
  have hNh : Integrable N (history (t + 1)) :=
    int_bounded (future_measurable hpol _) (future_bounds hr)
  have hF : Integrable (future r p policy t) (history t) :=
    int_bounded (future_measurable hpol _) (future_bounds hr)
  have hNprod : Measurable (fun x : ℝ × (Fin t → ℝ) => N (Fin.snoc x.2 x.1)) := by
    have hm : Measurable (fun x => N (historyEquiv t x)) :=
      (future_measurable hpol _).comp (historyEquiv t).measurable
    simpa only [historyEquiv_apply] using hm
  have hB : Integrable B (history t) :=
    (int_bounded (μ := angleLaw.prod (history t)) hNprod
      (fun x => future_bounds hr (Fin.snoc x.2 x.1))).integral_prod_right
  have hsum : tail r p policy t + residual r p policy (t + 1) =
      ∫ h, R h + B h ∂history t := by
    rw [integral_add hR hB, integral_indicator_one hS]
    exact congrArg (tail r p policy t + ·) (integral_history_succ N hNh)
  have hstep (h : Fin t → ℝ) :
      R h + B h ≤ future r p policy t h ∧
        (Greedy r p policy → R h + B h = future r p policy t h) := by
    by_cases hh : h ∈ S
    · let q := position p policy t h
      let g : ℝ → ℝ := fun θ => max (value r (move q θ true)) (value r (move q θ false))
      have hq : q ∈ square r := survives_last hh
      have hfix : value r q = 1 + ∫ θ, g θ ∂angleLaw := by
        simpa [bellman, hq, g] using value_fixed hr q
      have hgi : Integrable g angleLaw :=
        max_integrable ⟨value_measurable r, cap r, value_bounds hr⟩ q
      have hni : Integrable (fun θ => N (Fin.snoc h θ)) angleLaw :=
        int_bounded (hNprod.comp (measurable_id.prodMk measurable_const))
          (fun θ => future_bounds hr (Fin.snoc h θ))
      have hmove (θ : ℝ) : N (Fin.snoc h θ) =
          value r (move q θ (policy t (Fin.snoc h θ))) := by
        dsimp only [N]
        rw [future_succ, indicator_of_mem hh]
      have hFh : future r p policy t h = value r q := indicator_of_mem hh _
      have hRh : R h = 1 := indicator_of_mem hh _
      rw [hFh, hRh, hfix]
      constructor
      · apply add_le_add le_rfl
        apply integral_mono hni hgi
        intro θ
        change N (Fin.snoc h θ) ≤ g θ
        rw [hmove]
        cases policy t (Fin.snoc h θ)
        · exact le_max_right _ _
        · exact le_max_left _ _
      · intro hg
        congr 1
        apply integral_congr_ae (Eventually.of_forall fun θ => ?_)
        have hs : policy t (Fin.snoc h θ) = chooseSign r q θ := by
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hg t (Fin.snoc h θ)
        rw [hmove, hs]
        exact choose_max r q θ
    · have hzero (θ : ℝ) : N (Fin.snoc h θ) = 0 := by
        dsimp only [N]
        rw [future_succ, indicator_of_notMem hh]
      have hB0 : B h = 0 := by simp [B, hzero]
      have hR0 : R h = 0 := indicator_of_notMem hh _
      simp [hR0, hB0, future, show h ∉ survives r p policy t from hh]
  rw [hsum]
  exact ⟨integral_mono (hR.add hB) hF (fun h => (hstep h).1),
    fun hg => integral_congr_ae (Eventually.of_forall fun h => (hstep h).2 hg)⟩

private theorem residual_zero (r : ℝ) (p : Point) (policy : Policy) :
    residual r p policy 0 = value r p := by
  have hconst (h : Fin 0 → ℝ) : future r p policy 0 h = value r p := by
    by_cases hp : p ∈ square r
    · simp [future, (survives_zero r p policy h).2 hp, position]
    · have hh : h ∉ survives r p policy 0 := fun hh => hp ((survives_zero r p policy h).1 hh)
      simp [future, hh, value_outside hp]
  simp [residual, hconst]

private theorem payoff_partial {r : ℝ} (hr : 2 ≤ r) {p : Point} {policy : Policy}
    (hpol : Admissible policy) (n : ℕ) :
    ((∑ t ∈ Finset.range n, tail r p policy t) + residual r p policy n ≤ value r p) ∧
      (Greedy r p policy →
        (∑ t ∈ Finset.range n, tail r p policy t) + residual r p policy n = value r p) := by
  induction n with
  | zero => simp [residual_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hs := payoff_step hr (p := p) hpol n
    exact ⟨(add_le_add le_rfl hs.1).trans ih.1, fun hg => by rw [hs.2 hg, ih.2 hg]⟩

private theorem payoff_total {r : ℝ} (hr : 2 ≤ r) {p : Point} {policy : Policy}
    (hpol : Admissible policy) :
    expectedExit r p policy ≤ ENNReal.ofReal (value r p) ∧
      (Greedy r p policy → expectedExit r p policy = ENNReal.ofReal (value r p)) := by
  have hpartial (n : ℕ) : ∑ t ∈ Finset.range n, tail r p policy t ≤ value r p :=
    le_trans (le_add_of_nonneg_right (residual_bounds hr hpol n).1) (payoff_partial hr hpol n).1
  have hn (t : ℕ) : 0 ≤ tail r p policy t := measureReal_nonneg
  have hsum : Summable (tail r p policy) := summable_of_sum_range_le hn hpartial
  have hconvert : expectedExit r p policy = ENNReal.ofReal (∑' t, tail r p policy t) := by
    rw [expectedExit, ENNReal.ofReal_tsum_of_nonneg hn hsum]
    congr 1
    funext t
    exact (ENNReal.ofReal_toReal (measure_ne_top (history t) (survives r p policy t))).symm
  rw [hconvert]
  refine ⟨ENNReal.ofReal_le_ofReal (hsum.tsum_le_of_sum_range_le hpartial), ?_⟩
  intro hg
  congr 1
  have ht := hsum.tendsto_atTop_zero.const_mul (cap r)
  have hz : Tendsto (residual r p policy) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => cap r * tail r p policy n) atTop (𝓝 0) by simpa using ht)
    · exact fun n => (residual_bounds hr hpol n).1
    · exact fun n => (residual_bounds hr hpol n).2
  have heq : (fun n => (∑ t ∈ Finset.range n, tail r p policy t) + residual r p policy n) =
      fun _ => value r p :=
    funext fun n => (payoff_partial hr hpol n).2 hg
  have hlim := hsum.hasSum.tendsto_sum_nat.add hz
  rw [heq, add_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end OMA.S_mo_431839

open OMA.S_mo_431839 in
theorem OMA.solution : type_of% @OMA.S_mo_431839.main := by
  intro r hr
  have h := payoff_total hr (p := (0, 0)) (optimal_admissible r)
  have hopt := h.2 (optimal_greedy r)
  exact ⟨value_measurable r, value_fixed hr, error_bound hr, optimal_admissible r, hopt,
    fun policy hp => (payoff_total hr hp).1.trans_eq hopt.symm⟩
