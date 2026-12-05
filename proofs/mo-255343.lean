import OMAStatements.S_mo_255343

open OMA.S_mo_255343
open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Mo255343

noncomputable def period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := by
  unfold period
  positivity

noncomputable def wave (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)

lemma wave_add (m n : ℤ) (t : ℝ) :
    wave (m + n) t = wave m t * wave n t := by
  rw [wave, wave, wave, Int.cast_add, add_mul, add_mul, Complex.exp_add]

lemma wave_norm (n : ℤ) (t : ℝ) : ‖wave n t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma wave_conj (n : ℤ) (t : ℝ) :
    starRingEnd ℂ (wave n t) = wave (-n) t := by
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  simp

lemma wave_period (n : ℤ) : wave n period = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  use n
  push_cast [period]
  ring

lemma wave_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (wave n) ((n : ℂ) * Complex.I * wave n t) t := by
  have h' := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (n : ℂ) |>.mul_const Complex.I
  have q := (Complex.hasDerivAt_exp ((n : ℂ) * (t : ℂ) * Complex.I)).comp t h'
  have h1 : Complex.ofRealCLM 1 = (1 : ℂ) := Complex.ofReal_one
  convert q using 1 <;> (first | rfl | simp [h1, wave, mul_comm])

lemma wave_cont (n : ℤ) : Continuous (wave n) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv n t).continuousAt

lemma wave_integral (n : ℤ) :
    (∫ t in (0 : ℝ)..period, wave n t) = if n = 0 then (period : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [wave]
  · have hn' : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have h (t : ℝ) : HasDerivAt (fun x => wave n x / ((n : ℂ) * Complex.I)) (wave n t) t := by
      simpa [mul_comm ((n : ℂ) * Complex.I), hn'] using
        (wave_deriv n t).div_const ((n : ℂ) * Complex.I)
    rw [if_neg hn, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      ((wave_cont n).intervalIntegrable _ _), wave_period]
    simp [wave]

noncomputable def poly (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, c n * wave n t

lemma poly_cont (s : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly s c) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (wave_cont n)

lemma poly_deriv (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (poly s c) (poly s (fun n => (n : ℂ) * Complex.I * c n) t) t := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro n hn
  convert (wave_deriv n t).const_mul (c n) using 1 <;> (first | rfl | ring)

lemma integral_pair (m n : ℤ) (a b : ℂ) :
    (∫ t in (0 : ℝ)..period, (a * wave m t) * starRingEnd ℂ (b * wave n t)) =
      if m = n then (period : ℂ) * (a * starRingEnd ℂ b) else 0 := by
  have h (t : ℝ) : (a * wave m t) * starRingEnd ℂ (b * wave n t) =
      (a * starRingEnd ℂ b) * wave (m - n) t := by
    rw [map_mul, wave_conj, sub_eq_add_neg, wave_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, wave_integral]
  by_cases h : m = n <;> simp [h, sub_eq_zero, mul_comm]

lemma integral_poly_pair (s : Finset ℤ) (a b : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..period, poly s a t * starRingEnd ℂ (poly s b t)) =
      (period : ℂ) * ∑ n ∈ s, a n * starRingEnd ℂ (b n) := by
  classical
  unfold poly
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · simp only [integral_pair, Finset.sum_ite_eq, if_pos hi]
    · intro j hj
      exact ((continuous_const.mul (wave_cont i)).mul
        (Complex.continuous_conj.comp (continuous_const.mul (wave_cont j)))).intervalIntegrable _ _
  · intro i hi
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (wave_cont i)).mul
        (Complex.continuous_conj.comp (continuous_const.mul (wave_cont j)))

lemma integral_poly_sq (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..period, ‖poly s a t‖ ^ 2) =
      period * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
    ← intervalIntegral.integral_ofReal] using integral_poly_pair s a a


lemma shift_summable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f : ℤ → E}
    (h : Summable f) (k : ℤ) : Summable (fun n => f (n - k)) := by
  simpa [sub_eq_add_neg, Function.comp_def] using (Equiv.addRight (-k)).summable_iff.mpr h

lemma shift_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : ℤ → E)
    (k : ℤ) : (∑' n, f (n - k)) = ∑' n, f n := by
  simpa [sub_eq_add_neg, add_comm] using (Equiv.addRight (-k)).tsum_eq f

lemma square_summable (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Summable (fun n => ‖a n‖ ^ 2) := by
  classical
  have h0 : Summable (fun n : ℤ => if n = 0 then ‖a 0‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      rw [if_neg (by simpa using hn)])
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (ha.add h0)
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [if_neg hn, add_zero]
    have h : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |n| by
        by_cases h : 0 ≤ n
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg (by omega)]; omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ‖a n‖)]

lemma prod_summable (b : ℤ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hs : Summable (fun n => b n ^ 2)) (k : ℤ) :
    Summable (fun n => b n * b (n - k)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hb n) (hb _)) ?_
    ((hs.add (shift_summable hs k)).div_const 2)
  intro n
  nlinarith [sq_nonneg (b n - b (n - k))]

lemma corr_bound (b : ℤ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hs : Summable (fun n => b n ^ 2)) (k : ℤ) :
    (∑' n, b n * b (n - k)) ≤ ∑' n, b n ^ 2 := by
  calc
    _ ≤ ∑' n, (b n ^ 2 + b (n - k) ^ 2) / 2 :=
      (prod_summable b hb hs k).tsum_le_tsum
        (fun n => by nlinarith [sq_nonneg (b n - b (n - k))])
        ((hs.add (shift_summable hs k)).div_const 2)
    _ = _ := by
      rw [tsum_div_const, hs.tsum_add (shift_summable hs k), shift_tsum (fun n => b n ^ 2) k]
      ring

lemma square_tail (b : ℤ → ℝ) (hs : Summable (fun n => b n ^ 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℤ, (∑' n, if n ∈ s then 0 else b n ^ 2) < δ := by
  classical
  obtain ⟨s, hs'⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs.hasSum) δ hδ)
  refine ⟨s, ?_⟩
  let f : ℤ → ℝ := fun n => if n ∈ s then b n ^ 2 else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := s) (by
    intro n hn
    simp [f, hn])
  have he : (fun n => if n ∈ s then 0 else b n ^ 2) = (fun n => b n ^ 2) - f := by
    funext n
    by_cases hn : n ∈ s <;> simp [f, hn]
  rw [he]
  change (∑' n : ℤ, (b n ^ 2 - f n)) < δ
  rw [hs.tsum_sub hf, tsum_eq_sum (s := s) (f := f) (by
    intro n hn
    simp [f, hn])]
  have h := hs' s le_rfl
  rw [Real.dist_eq, abs_sub_comm] at h
  simp only [f, Finset.sum_ite_mem, Finset.inter_self]
  exact (le_abs_self _).trans_lt h

lemma corr_small (b : ℤ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hs : Summable (fun n => b n ^ 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℤ, ∀ k ∉ s, (∑' n, b n * b (n - k)) ≤ δ := by
  classical
  let E := ∑' n, b n ^ 2
  have hE : 0 ≤ E := tsum_nonneg fun n => sq_nonneg _
  let η := δ / (2 * (E + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨s, ht⟩ := square_tail b hs (show 0 < η * δ / 2 by positivity)
  refine ⟨(s ×ˢ s).image (fun p => p.1 - p.2), ?_⟩
  intro k hk
  let f : ℤ → ℝ := fun n => if n ∈ s then 0 else b n ^ 2
  have hf : Summable f :=
    Summable.of_nonneg_of_le (fun n => by dsimp [f]; split <;> positivity)
      (fun n => by dsimp [f]; split <;> simp [sq_nonneg]) hs
  have hpt (n : ℤ) :
      b n * b (n-k) ≤ (f n + f (n-k)) / (2 * η) +
        η * (b n ^ 2 + b (n-k) ^ 2) / 2 := by
    have H := (le_div_iff₀ (show 0 < 2 * η by positivity)).mpr
      (show b n * b (n-k) * (2 * η) ≤ f n + f (n-k) +
        (η * (b n ^ 2 + b (n-k) ^ 2) / 2) * (2 * η) by
        by_cases hn : n ∈ s
        · have hm : n - k ∉ s := by
            intro hm
            apply hk
            exact Finset.mem_image.mpr ⟨(n, n-k), by simp [hn, hm], by simp⟩
          simp only [f, if_pos hn, if_neg hm, zero_add]
          nlinarith [sq_nonneg (η * b n - b (n-k)), sq_nonneg (η * b (n-k))]
        · have hfn : 0 ≤ f (n-k) := by dsimp [f]; split <;> positivity
          simp only [f, if_neg hn] at *
          nlinarith [sq_nonneg (b n - η * b (n-k)), sq_nonneg (η * b n)])
    rw [add_div, mul_div_cancel_right₀ _ (show (2 * η) ≠ 0 by positivity)] at H
    exact H
  calc
    _ ≤ ∑' n, ((f n + f (n-k)) / (2 * η) +
        η * (b n ^ 2 + b (n-k) ^ 2) / 2) :=
      (prod_summable b hb hs k).tsum_le_tsum hpt
        (((hf.add (shift_summable hf k)).div_const _).add
          (((hs.add (shift_summable hs k)).mul_left η).div_const 2))
    _ = (∑' n, f n) / η + η * E := by
      rw [((hf.add (shift_summable hf k)).div_const (2 * η)).tsum_add
        (((hs.add (shift_summable hs k)).mul_left η).div_const 2)]
      simp only [tsum_div_const, tsum_mul_left]
      rw [hf.tsum_add (shift_summable hf k), hs.tsum_add (shift_summable hs k),
        shift_tsum f k, shift_tsum (fun n => b n ^ 2) k]
      unfold E
      field_simp
      ring
    _ ≤ δ := by
      have A : (∑' n, f n) / η < δ / 2 := (div_lt_iff₀ hη).mpr (by
        rw [mul_comm (δ / 2)]
        exact ht.trans_le (by ring_nf; rfl))
      have B : η * E ≤ δ / 2 := by
        dsimp [η]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      linarith


noncomputable def band (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

lemma band_mem {n : ℤ} {N : ℕ} : n ∈ band N ↔ |(n : ℝ)| ≤ N := by
  rw [band, Finset.mem_Icc, abs_le]
  exact_mod_cast Iff.rfl

lemma band_card (N : ℕ) : (band N).card = 2 * N + 1 := by
  rw [band, Int.card_Icc]
  omega

noncomputable def weight (N : ℕ) (n : ℤ) : ℝ := max 0 (1 - |(n : ℝ)| / N)

lemma weight_nonneg (N : ℕ) (n : ℤ) : 0 ≤ weight N n := le_max_left _ _

lemma weight_le_one (N : ℕ) (n : ℤ) : weight N n ≤ 1 := by
  unfold weight
  exact max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (n : ℝ)) (Nat.cast_nonneg N)])

lemma weight_off {N : ℕ} {n : ℤ} (hN : 0 < N) (hn : n ∉ band N) : weight N n = 0 := by
  have H : (N : ℝ) ≤ |(n : ℝ)| := le_of_lt (lt_of_not_ge (fun h => hn (band_mem.mpr h)))
  unfold weight
  rw [max_eq_left]
  linarith [(le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mpr (by simpa using H : (1 : ℝ) * N ≤ |(n : ℝ)|)]

lemma weight_zero (N : ℕ) : weight N 0 = 1 := by norm_num [weight]

lemma weight_neg (N : ℕ) (n : ℤ) : weight N (-n) = weight N n := by simp [weight]

lemma weight_lip {N : ℕ} (hN : 0 < N) (n m : ℤ) :
    |weight N n - weight N m| ≤ |((n - m : ℤ) : ℝ)| / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have H : |(n : ℝ)| - |(m : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by
    push_cast
    exact abs_sub_abs_le_abs_sub _ _
  have J : |(m : ℝ)| - |(n : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by
    simpa [abs_sub_comm] using (abs_sub_abs_le_abs_sub (m : ℝ) (n : ℝ))
  have L := div_le_div_of_nonneg_right H hN'.le
  have R := div_le_div_of_nonneg_right J hN'.le
  rw [sub_div] at L R
  rw [abs_le]
  unfold weight
  rcases le_total (0 : ℝ) (1 - |(n : ℝ)| / N) with hn | hn <;>
    rcases le_total (0 : ℝ) (1 - |(m : ℝ)| / N) with hm | hm <;>
    simp only [max_eq_right, max_eq_left, hn, hm] <;> constructor <;>
    linarith [div_nonneg (abs_nonneg (((n - m : ℤ) : ℝ))) hN'.le]

noncomputable def kdiff (N : ℕ) (n k : ℤ) : ℝ :=
  weight N k - weight N n * weight N (n-k)

lemma kdiff_le {N : ℕ} (hN : 0 < N) (n k : ℤ) :
    |kdiff N n k| ≤ (2 / (N : ℝ)) * (Real.sqrt |(n : ℝ)| * Real.sqrt |((n-k : ℤ) : ℝ)|) := by
  have H (p q : ℤ) : |weight N (p-q) - weight N p * weight N q| ≤ 2 * (|(p : ℝ)| / N) := by
    have H₁ := weight_lip hN (p-q) (-q)
    have he : p - q - -q = p := by omega
    rw [he, weight_neg] at H₁
    have H₂ := weight_lip hN p 0
    rw [weight_zero, sub_zero, abs_sub_comm] at H₂
    have H₃ : 0 ≤ 1 - weight N p := sub_nonneg.mpr (weight_le_one N p)
    rw [abs_of_nonneg H₃] at H₂
    calc
      _ = |(weight N (p-q) - weight N q) + (1 - weight N p) * weight N q| := by
        congr 1
        ring
      _ ≤ |weight N (p-q) - weight N q| + |(1 - weight N p) * weight N q| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg H₃ (weight_nonneg N q))]
        nlinarith [mul_nonneg H₃ (sub_nonneg.mpr (weight_le_one N q))]
  have e : n - (n-k) = k := by omega
  have e' : n-k-n = -k := by omega
  have h₁ := H n (n-k)
  have h₂ := H (n-k) n
  rw [e] at h₁
  rw [e', weight_neg, mul_comm (weight N (n-k))] at h₂
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have lift (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      x ≤ Real.sqrt x * Real.sqrt y := by
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _)
  have hC : 0 ≤ (2 : ℝ) / N := div_nonneg (by norm_num) hN'.le
  rcases le_total |(n : ℝ)| |((n-k : ℤ) : ℝ)| with h | h
  · calc
      _ ≤ 2 * (|(n : ℝ)| / N) := h₁
      _ = (2 / (N : ℝ)) * |(n : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lift _ _ (abs_nonneg _) h) hC
  · calc
      _ ≤ 2 * (|((n-k : ℤ) : ℝ)| / N) := h₂
      _ = (2 / (N : ℝ)) * |((n-k : ℤ) : ℝ)| := by ring
      _ ≤ _ := by
        rw [mul_comm (Real.sqrt |(n : ℝ)|)]
        exact mul_le_mul_of_nonneg_left (lift _ _ (abs_nonneg _) h) hC

noncomputable def mass (a : ℤ → ℂ) (n : ℤ) : ℝ := Real.sqrt |(n : ℝ)| * ‖a n‖

lemma mass_nonneg (a : ℤ → ℂ) (n : ℤ) : 0 ≤ mass a n := by unfold mass; positivity

lemma mass_sq (a : ℤ → ℂ) (n : ℤ) : mass a n ^ 2 = |(n : ℝ)| * ‖a n‖ ^ 2 := by
  rw [mass, mul_pow, Real.sq_sqrt (abs_nonneg _)]

noncomputable def coeff (a : ℤ → ℂ) (N : ℕ) (n : ℤ) : ℂ := (weight N n : ℂ) * a n

noncomputable def defect (a : ℤ → ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  ∑' n, (kdiff N n k : ℂ) * (a n * starRingEnd ℂ (a (n-k)))

lemma defect_bound (a : ℤ → ℂ) (ha : Summable (fun n => mass a n ^ 2))
    {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖defect a N k‖ ≤ (2 / (N : ℝ)) * ∑' n, mass a n * mass a (n-k) := by
  have hpt (n : ℤ) :
      ‖(kdiff N n k : ℂ) * (a n * starRingEnd ℂ (a (n-k)))‖ ≤
        (2 / (N : ℝ)) * (mass a n * mass a (n-k)) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    calc
      _ ≤ (2 / (N : ℝ)) * (Real.sqrt |(n : ℝ)| * Real.sqrt |((n-k : ℤ) : ℝ)|) *
          (‖a n‖ * ‖a (n-k)‖) :=
        mul_le_mul_of_nonneg_right (kdiff_le hN n k) (by positivity)
      _ = _ := by unfold mass; ring
  have hs := (prod_summable (mass a) (mass_nonneg a) ha k).mul_left (2 / (N : ℝ))
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs
  rw [defect, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hpt hs)


lemma band_sub {N : ℕ} {n m : ℤ} (hn : n ∈ band N) (hm : m ∈ band N) :
    n - m ∈ band (2*N) := by
  rw [band_mem] at hn hm ⊢
  push_cast
  rw [abs_le] at hn hm ⊢
  constructor <;> linarith

lemma coeff_off (a : ℤ → ℂ) {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ∉ band N) :
    coeff a N n = 0 := by simp [coeff, weight_off hN hn]

lemma corr_summable (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2)) (k : ℤ) :
    Summable (fun n => a n * starRingEnd ℂ (a (n-k))) := by
  apply Summable.of_norm
  simpa only [norm_mul, Complex.norm_conj] using
    prod_summable (fun n => ‖a n‖) (fun n => norm_nonneg _) ha k

lemma defect_eq (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) =
      if k = 0 then 1 else 0)
    {N : ℕ} (hN : 0 < N) (k : ℤ) :
    defect a N k = (if k = 0 then 1 else 0) -
      ∑ n ∈ band N, coeff a N n * starRingEnd ℂ (coeff a N (n-k)) := by
  classical
  have H (n : ℤ) :
      (kdiff N n k : ℂ) * (a n * starRingEnd ℂ (a (n-k))) =
      (weight N k : ℂ) * (a n * starRingEnd ℂ (a (n-k))) -
        coeff a N n * starRingEnd ℂ (coeff a N (n-k)) := by
    simp only [kdiff, coeff, Complex.ofReal_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  have hfin : ∀ n ∉ band N,
      coeff a N n * starRingEnd ℂ (coeff a N (n-k)) = 0 := by
    intro n hn
    simp [coeff_off a hN hn]
  have hsum : Summable (fun n => coeff a N n * starRingEnd ℂ (coeff a N (n-k))) :=
    summable_of_ne_finset_zero hfin
  have horth' : (∑' n, a n * starRingEnd ℂ (a (n-k))) = if k = 0 then 1 else 0 := by
    simpa [sub_eq_add_neg] using horth (-k)
  simp_rw [defect, H]
  rw [((corr_summable a ha k).mul_left (weight N k : ℂ)).tsum_sub hsum,
    tsum_mul_left, tsum_eq_sum hfin, horth']
  split_ifs with hk <;> simp [hk, weight_zero]

lemma sum_shift_coeff (a : ℤ → ℂ) {N : ℕ} (hN : 0 < N)
    {n : ℤ} (hn : n ∈ band N) (t : ℝ) :
    (∑ k ∈ band (2*N), coeff a N n * starRingEnd ℂ (coeff a N (n-k)) * wave k t) =
      ∑ m ∈ band N, coeff a N n * starRingEnd ℂ (coeff a N m) * wave (n-m) t := by
  have h₁ : ∀ k ∉ band (2*N),
      coeff a N n * starRingEnd ℂ (coeff a N (n-k)) * wave k t = 0 := by
    intro k hk
    have H : n-k ∉ band N := by
      intro hm
      apply hk
      convert band_sub hn hm using 1
      omega
    simp [coeff_off a hN H]
  have h₂ : ∀ m ∉ band N,
      coeff a N n * starRingEnd ℂ (coeff a N m) * wave (n-m) t = 0 := by
    intro m hm
    simp [coeff_off a hN hm]
  have e₁ := tsum_eq_sum (L := SummationFilter.unconditional ℤ) h₁
  have e₂ := tsum_eq_sum (L := SummationFilter.unconditional ℤ) h₂
  rw [← e₁, ← e₂]
  let f : ℤ → ℂ := fun m => coeff a N n * starRingEnd ℂ (coeff a N m) * wave (n-m) t
  convert (Equiv.subLeft n).tsum_eq f using 2
  funext k
  change _ = _ * wave (n-(n-k)) t
  simp [Equiv.subLeft_apply, show n - (n-k) = k by omega]

lemma poly_defect (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n+k)) =
      if k = 0 then 1 else 0)
    {N : ℕ} (hN : 0 < N) (t : ℝ) :
    poly (band (2*N)) (defect a N) t =
      1 - poly (band N) (coeff a N) t * starRingEnd ℂ (poly (band N) (coeff a N) t) := by
  classical
  unfold poly
  simp_rw [defect_eq a ha horth hN, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have h0 : (0 : ℤ) ∈ band (2*N) := band_mem.mpr (by simp)
  have hc : (∑ k ∈ band (2*N), (if k = 0 then (1 : ℂ) else 0) * wave k t) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [wave]
    · intro k hk hk'
      simp [hk']
    · exact fun H => (H h0).elim
  rw [hc]
  congr 1
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [sum_shift_coeff a hN hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul, wave_conj, sub_eq_add_neg, wave_add]
  ring


lemma exp_integral_ratio {p q : ℝ → ℂ} (hp : ∀ t, HasDerivAt p (q t) t)
    (hq : Continuous q) (hn : ∀ t, p t ≠ 0) (hend : p period = p 0) :
    Complex.exp (∫ t in (0 : ℝ)..period, q t / p t) = 1 := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hr : Continuous (fun t => q t / p t) := hq.div hc hn
  let G (t : ℝ) : ℂ := ∫ x in (0 : ℝ)..t, q x / p x
  have hG (t : ℝ) : HasDerivAt G (q t / p t) t :=
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
  let H (t : ℝ) := Complex.exp (-G t) * p t
  have hH (t : ℝ) : HasDerivAt H (0 : ℂ) t := by
    have D := ((Complex.hasDerivAt_exp (-G t)).comp t (hG t).neg).mul (hp t)
    convert D using 1 <;> (first | rfl | (simp only [Function.comp_apply, Pi.neg_apply]; field_simp [hn t]; ring))
  have hz : (0 : ℂ) = H period - H 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t)
        (continuous_const.intervalIntegrable (0 : ℝ) period)
  have he : Complex.exp (-G period) * p 0 = 1 * p 0 := by
    have h := sub_eq_zero.mp hz.symm
    simpa [H, G, hend] using h
  have he' : Complex.exp (-G period) = 1 := mul_right_cancel₀ (hn 0) he
  simpa [Complex.exp_neg] using he'

lemma poly_period (s : Finset ℤ) (c : ℤ → ℂ) : poly s c period = poly s c 0 := by
  unfold poly
  apply Finset.sum_congr rfl
  intro i hi
  rw [wave_period]
  simp [wave]


noncomputable def defectSum (a : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ band (2*N), ‖defect a N k‖

lemma nat_div_tendsto_zero (c : ℝ) :
    Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

lemma weight_tendsto (n : ℤ) : Tendsto (fun N : ℕ => weight N n) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x := (1 : ℝ))).sub (nat_div_tendsto_zero |(n : ℝ)|)
  simpa [weight] using (tendsto_const_nhds (x := (0 : ℝ))).max H

lemma defectSum_tendsto (a : ℤ → ℂ) (ha : Summable (fun n => mass a n ^ 2)) :
    Tendsto (defectSum a) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 20
  let E := ∑' n, mass a n ^ 2
  have hE : 0 ≤ E := tsum_nonneg fun n => sq_nonneg _
  obtain ⟨s, hs⟩ := corr_small (mass a) (mass_nonneg a) ha (show 0 < δ by dsimp [δ]; positivity)
  have htail := (tendsto_order.mp (nat_div_tendsto_zero (2 * (s.card : ℝ) * E))).2
    (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), htail] with N hN htail
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb (k : ℤ) : ‖defect a N k‖ ≤ (2 / (N : ℝ)) * (δ + if k ∈ s then E else 0) := by
    refine (defect_bound a ha hN k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hk : k ∈ s
    · simp only [if_pos hk]
      exact (corr_bound (mass a) (mass_nonneg a) ha k).trans (by dsimp [δ]; linarith)
    · simpa [hk] using hs k hk
  have hc : (∑ k ∈ band (2*N), if k ∈ s then E else 0) ≤ (s.card : ℝ) * E := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hE
  have hnon : 0 ≤ defectSum a N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  calc
    defectSum a N ≤ ∑ k ∈ band (2*N), (2 / (N : ℝ)) * (δ + if k ∈ s then E else 0) :=
      Finset.sum_le_sum fun k _ => hb k
    _ ≤ (2 / (N : ℝ)) * ((4 * (N : ℝ) + 1) * δ + (s.card : ℝ) * E) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, band_card]
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < ε := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hδ : 0 ≤ δ := by dsimp [δ]; positivity
      have H : 2 / (N : ℝ) * ((4 * (N : ℝ) + 1) * δ + (s.card : ℝ) * E)
          ≤ 10 * δ + (2 * (s.card : ℝ) * E) / N := by
        apply (mul_le_mul_iff_right₀ hN').mp
        field_simp
        nlinarith [mul_nonneg hδ (sub_nonneg.mpr hN1)]
      exact H.trans_lt (by dsimp [δ] at *; linarith)

lemma norm_poly_le (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    ‖poly s c t‖ ≤ ∑ n ∈ s, ‖c n‖ := by
  unfold poly
  simpa only [norm_mul, wave_norm, mul_one] using norm_sum_le s (fun n => c n * wave n t)

lemma defect_sq_le (a : ℤ → ℂ) (ha : Summable (fun n => mass a n ^ 2))
    {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * (∫ t in (0 : ℝ)..period, ‖poly (band (2*N)) (defect a N) t‖ ^ 2)
      ≤ (period * (2 * ∑' n, mass a n ^ 2)) * defectSum a N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [integral_poly_sq, mul_left_comm]
  unfold defectSum
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ period_pos.le
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have h := (defect_bound a ha hN k).trans
    (mul_le_mul_of_nonneg_left (corr_bound (mass a) (mass_nonneg a) ha k) (by positivity))
  have H : (N : ℝ) * ‖defect a N k‖ ≤ 2 * ∑' n, mass a n ^ 2 := by
    have h' : ‖defect a N k‖ ≤ (2 * ∑' n, mass a n ^ 2) / (N : ℝ) :=
      h.trans_eq (by ring)
    simpa [mul_comm (N : ℝ)] using (le_div_iff₀ hN').mp h'
  simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right H (norm_nonneg _)

lemma coeff_norm (a : ℤ → ℂ) (N : ℕ) (n : ℤ) :
    ‖coeff a N n‖ = weight N n * ‖a n‖ := by
  simp [coeff, Complex.norm_real, abs_of_nonneg (weight_nonneg N n)]

lemma deriv_coeff_norm (a : ℤ → ℂ) (N : ℕ) (n : ℤ) :
    ‖(n : ℂ) * Complex.I * coeff a N n‖ = |(n : ℝ)| * (weight N n * ‖a n‖) := by
  simp only [norm_mul, coeff_norm, Complex.norm_I, mul_one, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs]

lemma scaled_deriv_sq_tendsto (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Tendsto (fun N : ℕ => (∫ t in (0 : ℝ)..period,
      ‖poly (band N) (fun n => (n : ℂ) * Complex.I * coeff a N n) t‖ ^ 2) / N) atTop (𝓝 0) := by
  let f (N : ℕ) (n : ℤ) := (|(n : ℝ)| * (weight N n * ‖a n‖)) ^ 2 / (N : ℝ)
  have hpoint (n : ℤ) : Tendsto (fun N => f N n) atTop (𝓝 0) := by
    have H := ((tendsto_const_nhds (x := |(n : ℝ)|)).mul
      ((weight_tendsto n).mul (tendsto_const_nhds (x := ‖a n‖)))).pow 2
    simpa [f, div_eq_mul_inv] using H.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hbound : ∀ᶠ N in (atTop : Filter ℕ), ∀ n : ℤ, ‖f N n‖ ≤ |(n : ℝ)| * ‖a n‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN n
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    by_cases hn : n ∈ band N
    · have h := band_mem.mp hn
      dsimp [f]
      apply (div_le_iff₀ hN').mpr
      calc
        _ ≤ (|(n : ℝ)| * ‖a n‖)^2 := by
          apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (mul_nonneg (weight_nonneg N n) (norm_nonneg _))) _ 2
          have hw : weight N n * ‖a n‖ ≤ ‖a n‖ := by
            simpa using mul_le_mul_of_nonneg_right (weight_le_one N n) (norm_nonneg (a n))
          exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left h (show 0 ≤ |(n : ℝ)| * ‖a n‖^2 by positivity)
          nlinarith
    · simpa [f, weight_off hN hn] using (show 0 ≤ |(n : ℝ)| * ‖a n‖ ^ 2 by positivity)
  have H := tendsto_tsum_of_dominated_convergence ha hpoint hbound
  have H' := H.const_mul period
  simp only [tsum_zero, mul_zero] at H'
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hf : ∀ n ∉ band N, f N n = 0 := by
    intro n hn
    simp [f, weight_off hN hn]
  rw [tsum_eq_sum hf, integral_poly_sq]
  simp only [f, deriv_coeff_norm]
  rw [← Finset.sum_div]
  ring


noncomputable abbrev pN (a : ℤ → ℂ) (N : ℕ) := poly (band N) (coeff a N)
noncomputable abbrev qN (a : ℤ → ℂ) (N : ℕ) :=
  poly (band N) (fun n => (n : ℂ) * Complex.I * coeff a N n)
noncomputable abbrev dN (a : ℤ → ℂ) (N : ℕ) := poly (band (2*N)) (defect a N)

lemma poly_norm_lower (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n+k)) =
      if k = 0 then 1 else 0)
    {N : ℕ} (hN : 0 < N) (hs : defectSum a N < 1 / 2) (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖pN a N t‖ := by
  have H := (norm_poly_le (band (2*N)) (defect a N) t).trans_lt hs
  rw [poly_defect a ha horth hN, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at H
  have H' := (le_abs_self (1 - ‖pN a N t‖ ^ 2)).trans_lt H
  have h := norm_nonneg (pN a N t)
  by_contra! hh
  nlinarith [mul_nonneg h (sub_nonneg.mpr hh.le)]

lemma integral_error (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n+k)) =
      if k = 0 then 1 else 0)
    {N : ℕ} (hN : 0 < N) (hs : defectSum a N < 1 / 2) :
    ‖(∫ t in (0 : ℝ)..period, qN a N t / pN a N t) -
      (∫ t in (0 : ℝ)..period, qN a N t * starRingEnd ℂ (pN a N t))‖ ≤
      (N : ℝ) * (∫ t in (0 : ℝ)..period, ‖dN a N t‖ ^ 2) +
      (∫ t in (0 : ℝ)..period, ‖qN a N t‖ ^ 2) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL := poly_norm_lower a ha horth hN hs
  have hne (t : ℝ) : pN a N t ≠ 0 := by
    intro ht
    have := hL t
    rw [ht, norm_zero] at this
    norm_num at this
  have hcontL : Continuous (fun t => qN a N t / pN a N t) :=
    (poly_cont _ _).div (poly_cont _ _) hne
  have hcontR : Continuous (fun t => qN a N t * starRingEnd ℂ (pN a N t)) :=
    (poly_cont _ _).mul (Complex.continuous_conj.comp (poly_cont _ _))
  have hpt (t : ℝ) :
      ‖qN a N t / pN a N t - qN a N t * starRingEnd ℂ (pN a N t)‖ ≤
        (N : ℝ) * ‖dN a N t‖ ^ 2 + ‖qN a N t‖ ^ 2 / N := by
    have hx : qN a N t / pN a N t - qN a N t * starRingEnd ℂ (pN a N t) =
        qN a N t * dN a N t / pN a N t := by
      rw [show dN a N t = _ from poly_defect a ha horth hN t]
      field_simp [hne t]
    rw [hx, norm_div, norm_mul]
    calc
      _ ≤ 2 * ‖qN a N t‖ * ‖dN a N t‖ := by
        apply (div_le_iff₀ (norm_pos_iff.mpr (hne t))).mpr
        have := mul_le_mul_of_nonneg_left (hL t)
          (show 0 ≤ 2 * ‖qN a N t‖ * ‖dN a N t‖ by positivity)
        linarith
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ hN').mp
        have hz : (N : ℝ) * (‖qN a N t‖ ^ 2 / N) = ‖qN a N t‖ ^ 2 := by
          field_simp
        rw [mul_add, hz]
        nlinarith [sq_nonneg ((N : ℝ) * ‖dN a N t‖ - ‖qN a N t‖)]
  have hcont₁ : Continuous (fun t => (N : ℝ) * ‖dN a N t‖ ^ 2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  have hcont₂ : Continuous (fun t => ‖qN a N t‖ ^ 2 / (N : ℝ)) :=
    ((poly_cont _ _).norm.pow 2).div_const _
  rw [← intervalIntegral.integral_sub (hcontL.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ t in (0 : ℝ)..period,
        ‖qN a N t / pN a N t - qN a N t * starRingEnd ℂ (pN a N t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm period_pos.le
    _ ≤ ∫ t in (0 : ℝ)..period, ((N : ℝ) * ‖dN a N t‖ ^ 2 + ‖qN a N t‖ ^ 2 / N) :=
      intervalIntegral.integral_mono period_pos.le
        ((hcontL.sub hcontR).norm.intervalIntegrable _ _)
        ((hcont₁.add hcont₂).intervalIntegrable _ _) hpt
    _ = _ := by
      rw [intervalIntegral.integral_add (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div]

noncomputable def signedFinite (a : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ band N, (n : ℝ) * ‖coeff a N n‖ ^ 2

lemma signedFinite_tendsto (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Tendsto (signedFinite a) atTop (𝓝 (∑' n : ℤ, (n : ℝ) * ‖a n‖ ^ 2)) := by
  let f (N : ℕ) (n : ℤ) := (n : ℝ) * ‖coeff a N n‖ ^ 2
  have hpoint (n : ℤ) : Tendsto (fun N => f N n) atTop (𝓝 ((n : ℝ) * ‖a n‖ ^ 2)) := by
    simp only [f, coeff_norm]
    simpa using (((weight_tendsto n).mul (tendsto_const_nhds (x := ‖a n‖))).pow 2).const_mul (n : ℝ)
  have hb : ∀ᶠ N in (atTop : Filter ℕ), ∀ n : ℤ, ‖f N n‖ ≤ |(n : ℝ)| * ‖a n‖ ^ 2 := by
    apply Filter.Eventually.of_forall
    intro N n
    rw [show f N n = (n : ℝ) * ‖coeff a N n‖ ^ 2 from rfl, norm_mul, Real.norm_eq_abs, norm_pow,
      norm_norm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [coeff_norm]
    simpa using mul_le_mul_of_nonneg_right (weight_le_one N n) (norm_nonneg (a n))
  apply (tendsto_tsum_of_dominated_convergence ha hpoint hb).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact tsum_eq_sum (s := band N) (by intro n hn; simp [f, coeff_off a hN hn])

lemma integral_weighted (a : ℤ → ℂ) (N : ℕ) :
    (∫ t in (0 : ℝ)..period, qN a N t * starRingEnd ℂ (pN a N t)) =
      ((period : ℂ) * Complex.I) * (signedFinite a N : ℂ) := by
  rw [integral_poly_pair, signedFinite]
  push_cast
  rw [mul_assoc]
  apply congrArg ((period : ℂ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_assoc ((n : ℂ) * Complex.I), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

end Mo255343
open Mo255343

theorem OMA.solution : type_of% @OMA.S_mo_255343.main := by
  intro a ha horth
  have ha₂ := square_summable a ha
  have ham : Summable (fun n => mass a n ^ 2) := by
    simpa only [mass_sq] using ha
  let S : ℝ := ∑' n : ℤ, (n : ℝ) * ‖a n‖ ^ 2
  let C : ℂ := (period : ℂ) * Complex.I
  let R (N : ℕ) : ℂ := ∫ t in (0 : ℝ)..period, qN a N t / pN a N t
  let W (N : ℕ) : ℂ := ∫ t in (0 : ℝ)..period, qN a N t * starRingEnd ℂ (pN a N t)
  have hevent := (tendsto_order.mp (defectSum_tendsto a ham)).2 (1/2) (by norm_num)
  have hW : Tendsto W atTop (𝓝 (C * (S : ℂ))) := by
    have H := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (signedFinite_tendsto a ha)).const_mul C
    apply H.congr'
    exact Filter.Eventually.of_forall fun N => (integral_weighted a N).symm
  have herr : Tendsto (fun N => R N - W N) atTop (𝓝 0) := by
    let B : ℝ := period * (2 * ∑' n, mass a n ^ 2)
    let F (N : ℕ) : ℝ :=
      B * defectSum a N + (∫ t in (0 : ℝ)..period, ‖qN a N t‖ ^ 2) / N
    have hF : Tendsto F atTop (𝓝 0) := by
      simpa only [F, mul_zero, zero_add] using
        ((defectSum_tendsto a ham).const_mul B).add (scaled_deriv_sq_tendsto a ha)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℕ), hevent, (tendsto_order.mp hF).2 ε hε]
      with N hN hsmall hFlt
    rw [dist_zero_right]
    exact ((integral_error a ha₂ horth hN hsmall).trans
      (add_le_add (defect_sq_le a ham hN) le_rfl)).trans_lt hFlt
  have hR : Tendsto R atTop (𝓝 (C * (S : ℂ))) := by
    have H := herr.add hW
    simp only [zero_add] at H
    exact H.congr' (Filter.Eventually.of_forall fun N => sub_add_cancel (R N) (W N))
  have hExp : Complex.exp (C * (S : ℂ)) = 1 := by
    have H := Complex.continuous_exp.continuousAt.tendsto.comp hR
    have he : (fun N => Complex.exp (R N)) =ᶠ[atTop] (fun _ : ℕ => (1 : ℂ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ), hevent] with N hN hs
      apply exp_integral_ratio (poly_deriv (band N) (coeff a N)) (poly_cont _ _)
        ?_ (poly_period _ _)
      intro t ht
      have hh := poly_norm_lower a ha₂ horth hN hs t
      change pN a N t = 0 at ht
      rw [ht, norm_zero] at hh
      norm_num at hh
    exact tendsto_nhds_unique (H.congr' he) tendsto_const_nhds
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hExp
  have hC : C ≠ 0 := mul_ne_zero (by exact_mod_cast period_pos.ne') Complex.I_ne_zero
  have hSm : (S : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ hC
    simpa [C, period, mul_comm] using hm
  have hsigned : Summable (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) := by
    apply Summable.of_norm
    simpa only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)] using ha
  have hz : S = (m : ℝ) := by simpa using congrArg Complex.re hSm
  exact ⟨m, hz ▸ hsigned.hasSum⟩
