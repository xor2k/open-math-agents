import OMAStatements.S_mo_504362

open MeasureTheory Set Function
open scoped NNReal unitInterval

namespace OMA.Mo504362

open OMA.S_mo_504362

private abbrev K : Set ℝ := Icc 0 1

private noncomputable def dy (d : ℕ) : ℝ := 1 / 2 ^ d

private theorem dy_pos (d : ℕ) : 0 < dy d := by
  unfold dy
  positivity

private theorem dy_le_one (d : ℕ) : dy d ≤ 1 := by
  unfold dy
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

private theorem dy_add (d e : ℕ) : dy (d + e) = dy d * dy e := by
  simp [dy, pow_add, one_div, mul_inv_rev, mul_comm]

private theorem dy_pow (d n : ℕ) : dy d ^ n = dy (d * n) := by
  rw [dy, div_pow, one_pow, ← pow_mul, dy]

private theorem nat_le_two (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)

private def degree (L : ℕ) : ℕ := 256 * (L + 1) * (L + 1)

private def loss (L d : ℕ) : ℕ := d * degree L + (4 * degree L + L + 1)

private noncomputable def moment (f : ℝ → ℝ) (a : ℝ) : ℝ := ∫ x, Real.exp (a * x) * f x

private theorem zero_off {f : ℝ → ℝ} {S : Set ℝ} (hf : support f ⊆ S)
    {x : ℝ} (hx : x ∉ S) : f x = 0 := by
  by_contra hn
  exact hx (hf hn)

private theorem weight_integrable {L : ℕ} {f w : ℝ → ℝ} (hf : admissible L f)
    (hw : ContinuousOn w K) : Integrable (fun x => w x * f x) := by
  have hc := (hw.mul hf.2.2.1.continuousOn).integrableOn_compact isCompact_Icc
    (μ := volume)
  have he : K.indicator (fun x => w x * f x) = fun x => w x * f x := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, zero_off hf.2.1 hx]
  rw [← he]
  exact hc.integrable_indicator measurableSet_Icc

private theorem norm_integral_K {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) :
    (∫ x in K, |f x|) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [zero_off hf.2.1 hx, abs_zero])]
  simpa only [Real.norm_eq_abs] using hf.2.2.2.1

private theorem int_const_K (c : ℝ) : (∫ _ : ℝ in K, c) = c := by
  simp [Measure.real, Real.volume_Icc]

private theorem norm_le {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {x : ℝ} (hx : x ∈ K) : |f x| ≤ (L : ℝ) + 1 := by
  have hi := setIntegral_mono_on (continuousOn_const.integrableOn_compact (μ := volume) (f := fun _ => |f x|) (K := K) isCompact_Icc)
    (hf.1.abs.integrableOn.add
      (continuousOn_const.integrableOn_compact (μ := volume) (f := fun _ => (L : ℝ)) isCompact_Icc)) measurableSet_Icc
    (fun y hy => show |f x| ≤ |f y| + (L : ℝ) from by
      have hd := hf.2.2.1.dist_le_mul x hx y hy
      simp only [Real.dist_eq, NNReal.coe_natCast] at hd
      have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hh := hd.trans (mul_le_of_le_one_right (Nat.cast_nonneg L) hxy)
      linarith only [(abs_sub_abs_le_abs_sub (f x) (f y)).trans hh])
  change (∫ _ : ℝ in K, |f x|) ≤ ∫ y in K, |f y| + (L : ℝ) at hi
  rw [int_const_K, integral_add hf.1.abs.integrableOn
    (continuousOn_const.integrableOn_compact isCompact_Icc), norm_integral_K hf, int_const_K] at hi
  linarith

private theorem exp_sep {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| ≤ |Real.exp p - Real.exp q| := by
  wlog h : q ≤ p generalizing p q
  · rw [abs_sub_comm p q, abs_sub_comm (Real.exp p) (Real.exp q)]
    exact this hq hp (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p - q)) (Real.exp_pos q).le
  have ht := mul_le_mul_of_nonneg_left (Real.one_le_exp hq) (sub_nonneg.mpr h)
  rw [← Real.exp_add, sub_add_cancel] at hh
  nlinarith only [hh, ht]

private theorem exp_upper {p q : ℝ} (hq : q ≤ 1)
    (h : |p - q| ≤ 1) : |Real.exp p - Real.exp q| ≤ 6 * |p - q| := by
  have he : Real.exp q ≤ 3 := (Real.exp_le_exp.mpr hq).trans Real.exp_one_lt_three.le
  calc
    |Real.exp p - Real.exp q| = |Real.exp (p - q) - 1| * Real.exp q := by
      calc
        _ = |(Real.exp (p - q) - 1) * Real.exp q| := by
          rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
        _ = _ := by rw [abs_mul, abs_of_pos (Real.exp_pos q)]
    _ ≤ (2 * |p - q|) * 3 := mul_le_mul (Real.abs_exp_sub_one_le h) he
      (Real.exp_pos _).le (by positivity)
    _ = _ := by ring


private noncomputable def gap (δ : ℝ) : ℝ := Real.exp δ - 1

private theorem gap_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    δ ≤ gap δ ∧ gap δ ≤ 2 * δ := by
  constructor
  · have := Real.add_one_le_exp δ
    unfold gap
    linarith
  · have hh := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, hδ'⟩)
    rw [abs_of_pos hδ] at hh
    exact (le_abs_self _).trans hh

private noncomputable def coordinate {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ K) : I :=
  ⟨(Real.exp (δ * x) - 1) / gap δ, by
    have hg : 0 < gap δ := by
      unfold gap
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)
    refine ⟨div_nonneg ?_ hg.le, (div_le_one hg).mpr ?_⟩
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ.le hx.1))
    · exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hδ.le hx.2)) _⟩

private noncomputable def sample (δ : ℝ) (u : I) : ℝ :=
  Real.log (1 + gap δ * (u : ℝ)) / δ

private theorem sample_spec {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (u : I) :
    sample δ u ∈ K ∧ Real.exp (δ * sample δ u) = 1 + gap δ * (u : ℝ) := by
  have hg := gap_bounds hδ hδ'
  have hu : 1 ≤ 1 + gap δ * (u : ℝ) := by
    linarith [mul_nonneg (hδ.le.trans hg.1) u.2.1]
  have hv : 1 + gap δ * (u : ℝ) ≤ Real.exp δ := by
    have := mul_le_of_le_one_right (hδ.le.trans hg.1) u.2.2
    unfold gap at this ⊢
    linarith
  have he : δ * sample δ u = Real.log (1 + gap δ * (u : ℝ)) := by
    unfold sample
    field_simp
  have hx : Real.exp (δ * sample δ u) = 1 + gap δ * (u : ℝ) := by
    rw [he, Real.exp_log (by linarith)]
  refine ⟨⟨?_, ?_⟩, hx⟩
  · have hh : Real.exp 0 ≤ Real.exp (δ * sample δ u) := by simpa only [Real.exp_zero, hx] using hu
    have := Real.exp_le_exp.mp hh
    exact nonneg_of_mul_nonneg_right this hδ
  · have hh : δ * sample δ u ≤ δ * 1 := by
      rw [mul_one, ← Real.exp_le_exp, hx]
      exact hv
    exact le_of_mul_le_mul_left hh hδ

private theorem sample_dist {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ K)
    (u : I) : |x - sample δ u| ≤ 2 * |(coordinate hδ hx : ℝ) - u| := by
  have hg := gap_bounds hδ hδ'
  have hs := sample_spec hδ hδ' u
  have hc : Real.exp (δ * x) = 1 + gap δ * (coordinate hδ hx : ℝ) := by
    change _ = 1 + gap δ * ((Real.exp (δ * x) - 1) / gap δ)
    have hne : gap δ ≠ 0 := (hδ.trans_le hg.1).ne'
    field_simp
    ring
  have hd := exp_sep (mul_nonneg hδ.le hx.1) (mul_nonneg hδ.le hs.1.1)
  rw [hc, hs.2, show δ * x - δ * sample δ u = δ * (x - sample δ u) by ring,
    show 1 + gap δ * (coordinate hδ hx : ℝ) - (1 + gap δ * (u : ℝ)) =
      gap δ * ((coordinate hδ hx : ℝ) - u) by ring,
    abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (hδ.trans_le hg.1)] at hd
  apply le_of_mul_le_mul_left _ hδ
  exact hd.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hg.2]) (abs_nonneg _))

private theorem approximation {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ K) :
    |(∑ k : Fin (degree L + 1), f (sample δ (bernstein.z k)) *
      bernstein (degree L) k (coordinate hδ hx)) - f x| ≤ 1 / 8 := by
  let n := degree L
  let u := coordinate hδ hx
  have hn : n ≠ 0 := by dsimp [n, degree]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd (k : Fin (n + 1)) :
      |f (sample δ (bernstein.z k)) - f x| ≤
        1 / 16 + 16 * (L : ℝ)^2 * ((u : ℝ) - (bernstein.z k : ℝ))^2 := by
    have hs := (sample_spec hδ hδ' (bernstein.z k)).1
    have hh := hf.2.2.1.dist_le_mul x hx _ hs
    simp only [Real.dist_eq, NNReal.coe_natCast] at hh
    rw [abs_sub_comm (f (sample δ (bernstein.z k))) (f x)]
    refine hh.trans ((mul_le_mul_of_nonneg_left (sample_dist hδ hδ' hx (bernstein.z k))
      (Nat.cast_nonneg L)).trans ?_)
    change _ ≤ 1 / 16 + 16 * (L : ℝ)^2 * ((u : ℝ) - (bernstein.z k : ℝ))^2
    nlinarith only [sq_nonneg (4 * (L : ℝ) * |(u : ℝ) - (bernstein.z k : ℝ)| - 1 / 4),
      sq_abs ((u : ℝ) - (bernstein.z k : ℝ))]
  change |(∑ k : Fin (n + 1), f (sample δ (bernstein.z k)) * bernstein n k u) - f x| ≤ _
  rw [← show (∑ k : Fin (n + 1), (f (sample δ (bernstein.z k)) - f x) * bernstein n k u) =
    (∑ k : Fin (n + 1), f (sample δ (bernstein.z k)) * bernstein n k u) - f x by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, bernstein.probability, mul_one]]
  calc
    _ ≤ ∑ k : Fin (n + 1), |(f (sample δ (bernstein.z k)) - f x) * bernstein n k u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1),
        (1 / 16 + 16 * (L : ℝ)^2 * ((u : ℝ) - (bernstein.z k : ℝ))^2) * bernstein n k u := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_right (hd k) bernstein_nonneg
    _ = 1 / 16 + 16 * (L : ℝ)^2 * ((u : ℝ) * (1 - (u : ℝ)) / n) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        bernstein.probability, bernstein.variance hn, mul_one]
    _ ≤ 1 / 8 := by
      have hu : (u : ℝ) * (1 - (u : ℝ)) ≤ 1 :=
        (mul_le_of_le_one_right u.2.1 (by linarith [u.2.1])).trans u.2.2
      have hnL : 256 * (L : ℝ)^2 ≤ (n : ℝ) := by
        dsimp [n, degree]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
      have h := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hu hn'.le) (show 0 ≤ 16 * (L : ℝ)^2 by positivity)
      have hh : 16 * (L : ℝ)^2 * (1 / (n : ℝ)) ≤ 1 / 16 := by
        rw [← mul_div_assoc, mul_one]
        exact (div_le_iff₀ hn').mpr (by linarith)
      linarith


private noncomputable def kernel (δ : ℝ) (k l : ℕ) (x : ℝ) : ℝ :=
  (Real.exp (δ * x) - 1)^k * (Real.exp δ - Real.exp (δ * x))^l

private noncomputable def mixed (f : ℝ → ℝ) (a δ : ℝ) (k l : ℕ) : ℝ :=
  ∫ x, (Real.exp (a * x) * kernel δ k l x) * f x

private theorem kernel_cont (δ : ℝ) (k l : ℕ) : Continuous (kernel δ k l) := by
  unfold kernel
  fun_prop

private theorem mixed_int {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (a δ : ℝ) (k l : ℕ) : Integrable (fun x => (Real.exp (a * x) * kernel δ k l x) * f x) :=
  weight_integrable hf (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (kernel_cont δ k l)).continuousOn)

private theorem mixed_succ_left {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (a δ : ℝ) (k l : ℕ) :
    mixed f a δ (k + 1) l = mixed f (a + δ) δ k l - mixed f a δ k l := by
  unfold mixed
  rw [← integral_sub (mixed_int hf (a + δ) δ k l) (mixed_int hf a δ k l)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [kernel, pow_succ, add_mul, Real.exp_add]
  ring

private theorem mixed_succ_right {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (a δ : ℝ) (k l : ℕ) :
    mixed f a δ k (l + 1) = Real.exp δ * mixed f a δ k l - mixed f (a + δ) δ k l := by
  unfold mixed
  rw [← integral_const_mul, ← integral_sub ((mixed_int hf a δ k l).const_mul _)
    (mixed_int hf (a + δ) δ k l)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [kernel, pow_succ, add_mul, Real.exp_add]
  ring

private theorem mixed_le {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {δ M : ℝ} (hδ : δ ≤ 1) (hM : 0 ≤ M) (k l : ℕ) (a : ℝ)
    (h : ∀ j : ℕ, j ≤ k + l → |moment f (a + j * δ)| ≤ M) :
    |mixed f a δ k l| ≤ 4 ^ (k + l) * M := by
  have shift (b : ℝ) (j : ℕ) : b + δ + (j : ℝ) * δ = b + ((j + 1 : ℕ) : ℝ) * δ := by
    push_cast
    ring
  induction k generalizing a with
  | zero =>
    simp only [zero_add] at h ⊢
    induction l generalizing a with
    | zero => simpa [mixed, moment, kernel] using h 0 (Nat.le_refl 0)
    | succ l ih =>
      rw [mixed_succ_right hf, pow_succ]
      have h₀ := ih a (fun j hj => h j (by omega))
      have h₁ := ih (a + δ) (fun j hj => by rw [shift]; exact h (j + 1) (by omega))
      have he : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ).trans Real.exp_one_lt_three.le
      have hh := abs_sub (Real.exp δ * mixed f a δ 0 l) (mixed f (a + δ) δ 0 l)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hh
      have hh' := mul_le_mul he h₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [hh, hh', h₁]
  | succ k ih =>
    rw [mixed_succ_left hf, show k + 1 + l = (k + l) + 1 by omega, pow_succ]
    have h₀ := ih a (fun j hj => h j (by omega))
    have h₁ := ih (a + δ) (fun j hj => by rw [shift]; exact h (j + 1) (by omega))
    have hh := abs_sub (mixed f (a + δ) δ k l) (mixed f a δ k l)
    linarith only [hh, h₀, h₁, mul_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (k + l)) hM]

private noncomputable def polynomialTest (L : ℕ) (f : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  ∑ k : Fin (degree L + 1), f (sample δ (bernstein.z k)) *
    (degree L).choose k * kernel δ k (degree L - k) x

private theorem test_cont (L : ℕ) (f : ℝ → ℝ) (δ : ℝ) :
    Continuous (polynomialTest L f δ) := by
  unfold polynomialTest
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (kernel_cont δ _ _)

private theorem test_eq {L : ℕ} {f : ℝ → ℝ} {δ x : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ K) :
    polynomialTest L f δ x =
      gap δ ^ degree L * ∑ k : Fin (degree L + 1),
        f (sample δ (bernstein.z k)) * bernstein (degree L) k (coordinate hδ hx) := by
  have hg : gap δ ≠ 0 := (hδ.trans_le (gap_bounds hδ hδ').1).ne'
  unfold polynomialTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [bernstein_apply]
  have hk : (k : ℕ) + (degree L - (k : ℕ)) = degree L := by omega
  change _ = _ * (_ * (_ * ((Real.exp (δ * x) - 1) / gap δ) ^ (k : ℕ) *
    (1 - (Real.exp (δ * x) - 1) / gap δ) ^ (degree L - k)))
  rw [show 1 - (Real.exp (δ * x) - 1) / gap δ =
      (Real.exp δ - Real.exp (δ * x)) / gap δ by
    field_simp
    unfold gap
    ring]
  rw [div_pow, div_pow]
  unfold kernel
  rw [show gap δ ^ degree L = gap δ ^ (k : ℕ) * gap δ ^ (degree L - k) by
    rw [← pow_add, hk]]
  field_simp


private theorem test_lower {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (5 / 8 : ℝ) * gap δ ^ degree L ≤
      ∫ x, (Real.exp (a * x) * polynomialTest L f δ x) * f x := by
  let c : ℝ := gap δ ^ degree L
  have hc : 0 ≤ c := pow_nonneg (hδ.le.trans (gap_bounds hδ hδ').1) _
  have hI : Integrable (fun x => (Real.exp (a * x) * polynomialTest L f δ x) * f x) :=
    weight_integrable hf (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul (test_cont L f δ)).continuousOn)
  have hL : IntegrableOn (fun x => c * ((13 / 8 : ℝ) * |f x| - 1)) K :=
    ((continuousOn_const.mul hf.2.2.1.continuousOn.abs).sub continuousOn_const
      |> continuousOn_const.mul).integrableOn_compact isCompact_Icc
  have hle := setIntegral_mono_on hL hI.integrableOn measurableSet_Icc (fun x hx => by
    have hh := approximation hf hδ hδ' hx
    let B : ℝ := ∑ k : Fin (degree L + 1), f (sample δ (bernstein.z k)) *
      bernstein (degree L) k (coordinate hδ hx)
    change |B - f x| ≤ 1 / 8 at hh
    have he : 1 ≤ Real.exp (a * x) := Real.one_le_exp (mul_nonneg ha hx.1)
    have he' : Real.exp (a * x) ≤ 3 := (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha])).trans Real.exp_one_lt_three.le
    have hE : |(B - f x) * f x| ≤ (1 / 8 : ℝ) * |f x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    have hF : -(3 / 8 : ℝ) * |f x| ≤ Real.exp (a * x) * ((B - f x) * f x) := by
      have hh' := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans hE) (Real.exp_pos (a * x)).le
      have hh'' := mul_le_mul_of_nonneg_right he' (show 0 ≤ (1 / 8 : ℝ) * |f x| by positivity)
      linarith only [hh', hh'']
    have hG := mul_le_mul_of_nonneg_right he (sq_nonneg (f x))
    have hH : (2 : ℝ) * |f x| - 1 ≤ f x ^ 2 := by
      nlinarith only [sq_nonneg (|f x| - 1), sq_abs (f x)]
    have hP : (13 / 8 : ℝ) * |f x| - 1 ≤ Real.exp (a * x) * B * f x := by
      linarith only [hF, hG, hH]
    rw [test_eq hδ hδ' hx]
    change c * ((13 / 8 : ℝ) * |f x| - 1) ≤ Real.exp (a * x) * (c * B) * f x
    calc
      _ ≤ c * (Real.exp (a * x) * B * f x) := mul_le_mul_of_nonneg_left hP hc
      _ = _ := by ring)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have habs : IntegrableOn (fun x => |f x|) K := hf.1.abs.integrableOn
  rw [integral_const_mul, integral_sub (habs.const_mul _) hconst,
    integral_const_mul, norm_integral_K hf, int_const_K,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [zero_off hf.2.1 hx, mul_zero])] at hle
  rw [show (5 / 8 : ℝ) * gap δ ^ degree L = c * (13 / 8 * 1 - 1) by
    change (5 / 8 : ℝ) * c = c * (13 / 8 * 1 - 1)
    ring]
  exact hle

private theorem test_upper {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {a δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hM : 0 ≤ M)
    (h : ∀ j : ℕ, j ≤ degree L → |moment f (a + j * δ)| ≤ M) :
    |∫ x, (Real.exp (a * x) * polynomialTest L f δ x) * f x| ≤
      2 ^ (4 * degree L + L) * M := by
  let n := degree L
  let coeff (k : Fin (n + 1)) : ℝ := f (sample δ (bernstein.z k)) * n.choose k
  have he : (∫ x, (Real.exp (a * x) * polynomialTest L f δ x) * f x) =
      ∑ k : Fin (n + 1), coeff k * mixed f a δ k (n - k) := by
    trans ∫ x, ∑ k : Fin (n + 1),
      coeff k * ((Real.exp (a * x) * kernel δ k (n - k) x) * f x)
    · apply integral_congr_ae
      filter_upwards [] with x
      unfold polynomialTest
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [coeff, n]
      ring
    · rw [integral_finsetSum _ (fun (k : Fin (n + 1)) _ => (mixed_int hf a δ k (n - k)).const_mul (coeff k))]
      exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  rw [he]
  have hcoeff (k : Fin (n + 1)) : |coeff k| ≤ ((L : ℝ) + 1) * 2 ^ n := by
    dsimp [coeff]
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n.choose (k : ℕ) : ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul (norm_le hf (sample_spec hδ hδ' (bernstein.z k)).1)
      (by exact_mod_cast Nat.choose_le_two_pow n k) (Nat.cast_nonneg _) (by positivity)
  have hk (k : Fin (n + 1)) : (k : ℕ) + (n - k) = n := by omega
  calc
    _ ≤ ∑ k : Fin (n + 1), |coeff k * mixed f a δ k (n - k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), (((L : ℝ) + 1) * 2 ^ n) * (4 ^ n * M) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have hh := mixed_le hf hδ' hM (k : ℕ) (n - k) a (by rw [hk]; exact h)
      rw [hk] at hh
      exact mul_le_mul (hcoeff k) hh (abs_nonneg _) (by positivity)
    _ = ((n : ℝ) + 1) * ((((L : ℝ) + 1) * 2 ^ n) * (4 ^ n * M)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ n * ((2 ^ L * 2 ^ n) * (4 ^ n * M)) := by
      gcongr
      · exact nat_le_two n
      · exact nat_le_two L
    _ = _ := by
      change _ = (2 : ℝ) ^ (4 * n + L) * M
      rw [pow_add, pow_mul]
      have hp : (2 : ℝ) ^ n * 2 ^ n * 4 ^ n = (2 ^ 4 : ℝ) ^ n := by
        rw [← mul_pow, ← mul_pow]
        norm_num
      calc
        _ = (2 ^ n * 2 ^ n * 4 ^ n) * (2 ^ L * M) := by ring
        _ = _ := by rw [hp]; ring

private theorem grid_bound {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ j : ℕ, j ≤ degree L ∧ dy (loss L d) ≤ |moment f (a + j * dy d)| := by
  by_contra! h
  have hu := test_upper hf (dy_pos d) (dy_le_one d) (dy_pos (loss L d)).le
    (fun j hj => (h j hj).le)
  have hl := test_lower hf ha ha' (dy_pos d) (dy_le_one d)
  have hh := hl.trans ((le_abs_self _).trans hu)
  have hpow : dy (d * degree L) ≤ gap (dy d) ^ degree L := by
    rw [← dy_pow]
    exact pow_le_pow_left₀ (dy_pos d).le (gap_bounds (dy_pos d) (dy_le_one d)).1 _
  have hdy : (2 : ℝ) ^ (4 * degree L + L) * dy (loss L d) = dy (d * degree L) / 2 := by
    unfold loss dy
    rw [pow_add _ (d * degree L), pow_succ]
    field_simp
  rw [hdy] at hh
  linarith only [hh, hpow, dy_pos (d * degree L)]


private theorem moment_integrable {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) (a : ℝ) :
    Integrable (fun x => Real.exp (a * x) * f x) :=
  weight_integrable hf (by fun_prop)

private theorem moment_dist {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :
    |moment f a - moment f b| ≤ 6 * |a - b| := by
  unfold moment
  rw [← integral_sub (moment_integrable hf a) (moment_integrable hf b)]
  calc
    _ ≤ ∫ x, |Real.exp (a * x) * f x - Real.exp (b * x) * f x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x => Real.exp (a * x) * f x - Real.exp (b * x) * f x))
    _ ≤ ∫ x, (6 * |a - b|) * |f x| := by
      apply integral_mono ((moment_integrable hf a).sub (moment_integrable hf b)).abs
        (hf.1.abs.const_mul _)
      intro x
      change |Real.exp (a * x) * f x - Real.exp (b * x) * f x| ≤ 6 * |a - b| * |f x|
      by_cases hx : x ∈ K
      · rw [← sub_mul, abs_mul]
        have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        have hdist : |a * x - b * x| ≤ |a - b| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hx.2
        have hp : b * x ≤ 1 := (mul_le_of_le_one_right hb.1 hx.2).trans hb.2
        exact mul_le_mul_of_nonneg_right
          ((exp_upper hp (hdist.trans hab)).trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))
          (abs_nonneg _)
      · simp [zero_off hf.2.1 hx]
    _ = _ := by
      rw [integral_const_mul, show (∫ x, |f x|) = 1 by
        simpa only [Real.norm_eq_abs] using hf.2.2.2.1, mul_one]

private noncomputable abbrev conv (f g : ℝ → ℝ) : ℝ → ℝ :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem moment_conv {Lf Lg : ℕ} {f g : ℝ → ℝ} (hf : admissible Lf f)
    (hg : admissible Lg g) (a : ℝ) : moment (conv f g) a = moment f a * moment g a := by
  have he (t : ℝ) : Real.exp (a * t) * conv f g t =
      conv (fun x => Real.exp (a * x) * f x) (fun x => Real.exp (a * x) * g x) t := by
    simp only [conv, convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show a * t = a * x + a * (t - x) by ring, Real.exp_add]
    ring
  unfold moment
  simp_rw [he]
  simpa only [ContinuousLinearMap.mul_apply'] using
    (integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (moment_integrable hf a) (moment_integrable hg a))

private theorem moment_conv_le {Lf Lg : ℕ} {f g : ℝ → ℝ} (hf : admissible Lf f)
    (hg : admissible Lg g) {a : ℝ} (ha : a ∈ K) :
    |moment (conv f g) a| ≤ 16 * ∫ t, ‖conv f g t‖ := by
  have hi := Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.1 hg.1
  have hs : support (conv f g) ⊆ Icc (0 : ℝ) 2 := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp
      (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) ht)
    exact ⟨by linarith [(hf.2.1 hx).1, (hg.2.1 hy).1],
      by linarith [(hf.2.1 hx).2, (hg.2.1 hy).2]⟩
  unfold moment
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, 16 * ‖conv f g t‖ := by
      apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
      filter_upwards [] with t
      change ‖Real.exp (a * t) * conv f g t‖ ≤ 16 * ‖conv f g t‖
      by_cases ht : t ∈ Icc (0 : ℝ) 2
      · rw [norm_mul, Real.norm_eq_abs (Real.exp (a * t)), abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h : a * t ≤ 2 := (mul_le_mul_of_nonneg_right ha.2 ht.1).trans (by simpa using ht.2)
        refine (Real.exp_le_exp.mpr h).trans ?_
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      · simp [zero_off hs ht]
    _ = _ := integral_const_mul _ _


private def firstLoss (L : ℕ) : ℕ := loss L (degree L + 1)

private def secondStep (Lf Lg : ℕ) : ℕ := firstLoss Lf + (degree Lg + 5)

private def exponent (p : ℕ × ℕ) : ℕ :=
  firstLoss p.1 + 1 + loss p.2 (secondStep p.1 p.2) + 4

private theorem exponent_computable : Computable exponent := by
  have degree_rec {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
      Primrec (fun p => degree (f p)) := by
    have h := Primrec.nat_add.comp hf (Primrec.const 1)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 256) h) h
  have loss_rec {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p => loss (f p) (g p)) := by
    have hn := degree_rec hf
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp hg hn)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hn) hf)
        (Primrec.const 1))
  have hf : Primrec (@Prod.fst ℕ ℕ) := Primrec.fst
  have hg : Primrec (@Prod.snd ℕ ℕ) := Primrec.snd
  have hA : Primrec (fun p : ℕ × ℕ => firstLoss p.1) :=
    loss_rec hf (Primrec.nat_add.comp (degree_rec hf) (Primrec.const 1))
  have hD : Primrec (fun p : ℕ × ℕ => secondStep p.1 p.2) :=
    Primrec.nat_add.comp hA (Primrec.nat_add.comp (degree_rec hg) (Primrec.const 5))
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hA (Primrec.const 1)) (loss_rec hg hD))
    (Primrec.const 4)).to_comp

private theorem grid_width (n e : ℕ) : (n : ℝ) * dy (n + e) ≤ dy e := by
  rw [dy_add, ← mul_assoc]
  apply mul_le_of_le_one_left (dy_pos e).le
  unfold dy
  rw [← mul_div_assoc, mul_one]
  exact div_le_one_of_le₀ (by linarith only [nat_le_two n]) (by positivity)

end OMA.Mo504362

open OMA.Mo504362

theorem OMA.solution : type_of% @OMA.S_mo_504362.main := by
  refine ⟨exponent, exponent_computable, ?_⟩
  intro Lf Lg f g hf hg
  let A := firstLoss Lf
  let D := secondStep Lf Lg
  let B := loss Lg D
  obtain ⟨j, hj, hjf⟩ := grid_bound hf (degree Lf + 1) (a := 0) (by norm_num) (by norm_num)
  let t : ℝ := (j : ℝ) * dy (degree Lf + 1)
  have htF : dy A ≤ |moment f t| := by
    change dy (loss Lf (degree Lf + 1)) ≤ |moment f ((j : ℝ) * dy (degree Lf + 1))|
    rw [zero_add] at hjf
    exact hjf
  have ht₀ : 0 ≤ t := mul_nonneg (Nat.cast_nonneg j) (dy_pos _).le
  have ht₁ : t ≤ 1 / 2 := by
    have h := (mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ degree Lf by exact_mod_cast hj)
      (dy_pos (degree Lf + 1)).le).trans (grid_width (degree Lf) 1)
    have h₁ : dy 1 = 1 / 2 := by norm_num [dy]
    simpa only [h₁] using h
  have ht : t ∈ K := ⟨ht₀, by linarith⟩
  obtain ⟨k, hk, hkg⟩ := grid_bound hg D ht.1 ht.2
  let u : ℝ := t + (k : ℝ) * dy D
  have huG : dy B ≤ |moment g u| := hkg
  have hstep : (k : ℝ) * dy D ≤ dy A / 32 := by
    have he : D = degree Lg + (A + 5) := by dsimp [D, A, secondStep]; omega
    have hk' : (k : ℝ) ≤ (degree Lg : ℝ) := by exact_mod_cast hk
    calc
      (k : ℝ) * dy D ≤ (degree Lg : ℝ) * dy D :=
        mul_le_mul_of_nonneg_right hk' (dy_pos D).le
      _ ≤ dy (A + 5) := by rw [he]; exact grid_width (degree Lg) (A + 5)
      _ = dy A / 32 := by
        rw [dy_add, show dy 5 = (1 : ℝ) / 32 by norm_num [dy]]
        ring
  have htu : t ≤ u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (dy_pos D).le)
  have hu : u ∈ K := by
    exact ⟨ht₀.trans htu, by dsimp [u]; linarith [dy_le_one A]⟩
  have hdist : |moment f t - moment f u| ≤ 6 * (dy A / 32) := by
    refine (moment_dist hf ht hu).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    dsimp [u]
    linarith
  have huF : dy (A + 1) ≤ |moment f u| := by
    have h := (abs_sub_abs_le_abs_sub (moment f t) (moment f u)).trans hdist
    rw [dy_add, show dy 1 = (1 : ℝ) / 2 by norm_num [dy]]
    linarith [dy_pos A]
  have hprod := mul_le_mul huF huG (dy_pos B).le (abs_nonneg _)
  rw [← abs_mul, ← moment_conv hf hg, ← dy_add] at hprod
  have hbound := hprod.trans (moment_conv_le hf hg hu)
  change dy ((A + 1 + B) + 4) ≤ _
  rw [dy_add, show dy 4 = (1 : ℝ) / 16 by norm_num [dy]]
  linarith
