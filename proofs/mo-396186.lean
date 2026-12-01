import OMAStatements.S_mo_396186
import Mathlib

namespace OMA.P396186
open Filter Topology

noncomputable def F (n : ℕ) (w : ℂ) : ℂ := 1 / (w - (n : ℂ)) ^ 2
noncomputable def f (w : ℂ) : ℂ := ∑' n : ℕ, F n w
noncomputable def T (N : ℕ) (w : ℂ) : ℂ := ∑' n : ℕ, F (n + N) w
noncomputable def N0 (z0 : ℂ) : ℕ := ⌈2 * (‖z0‖ + 1)⌉₊

lemma bound {z0 w : ℂ} (hw : ‖w - z0‖ ≤ 1) {n : ℕ} (hn : 2 * (‖z0‖ + 1) ≤ (n : ℝ)) :
    w - n ≠ 0 ∧ ‖F n w‖ ≤ 4 / (n : ℝ) ^ 2 := by
  have h0 : 0 < (n : ℝ) := by nlinarith [norm_nonneg z0]
  have h1 : (n : ℝ) / 2 ≤ ‖w - n‖ := by
    have e1 : ‖(n : ℂ)‖ - ‖w‖ ≤ ‖(n : ℂ) - w‖ := norm_sub_norm_le _ _
    have e2 : ‖(n : ℂ)‖ = n := by simp
    have e3 : ‖w‖ ≤ ‖z0‖ + 1 := by
      have := norm_sub_norm_le w z0
      linarith
    rw [norm_sub_rev] at e1
    linarith
  have h2 : 0 < ‖w - n‖ := by linarith
  refine ⟨norm_pos_iff.1 h2, ?_⟩
  unfold F
  rw [norm_div, norm_one, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((n : ℝ) / 2) ^ 2 ≤ ‖w - n‖ ^ 2 := by gcongr
  nlinarith

lemma summ_u (N : ℕ) : Summable (fun n : ℕ => 4 / ((n + N : ℕ) : ℝ) ^ 2) := by
  have := (summable_nat_add_iff N).2
    ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left 4)
  simpa [div_eq_mul_inv] using this

lemma N0_ge (z0 : ℂ) {N : ℕ} (hN : N0 z0 ≤ N) : 2 * (‖z0‖ + 1) ≤ (N : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast hN)

lemma tail_bound {z0 w : ℂ} (hw : ‖w - z0‖ ≤ 1) {N : ℕ} (hN : N0 z0 ≤ N) (n : ℕ) :
    w - ((n + N : ℕ) : ℂ) ≠ 0 ∧ ‖F (n + N) w‖ ≤ 4 / ((n + N : ℕ) : ℝ) ^ 2 :=
  bound hw ((N0_ge z0 hN).trans (by exact_mod_cast Nat.le_add_left N n))

lemma summ_F (w : ℂ) : Summable (fun n : ℕ => F n w) := by
  have : Summable (fun n : ℕ => F (n + N0 w) w) :=
    Summable.of_norm_bounded (summ_u (N0 w))
      (fun n => (tail_bound (z0 := w) (by simp) le_rfl n).2)
  exact (summable_nat_add_iff (N0 w)).1 this

lemma f_split (w : ℂ) (N : ℕ) : f w = ∑ n ∈ Finset.range N, F n w + T N w := by
  unfold f T
  exact ((summ_F w).sum_add_tsum_nat_add N).symm

lemma T_on (z0 : ℂ) {N : ℕ} (hN : N0 z0 ≤ N) :
    ContinuousOn (T N) (Metric.ball z0 1) ∧ DifferentiableOn ℂ (T N) (Metric.ball z0 1) := by
  have hne : ∀ n : ℕ, ∀ w ∈ Metric.ball z0 1, w - ((n + N : ℕ) : ℂ) ≠ 0 := fun n w hw =>
    (tail_bound (by rw [mem_ball_iff_norm] at hw; exact hw.le) hN n).1
  have hF : ∀ n : ℕ, DifferentiableOn ℂ (fun w => F (n + N) w) (Metric.ball z0 1) := by
    intro n w hw
    unfold F
    apply DifferentiableAt.differentiableWithinAt
    have := hne n w hw
    fun_prop (disch := simpa using this)
  have hb : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball z0 1 → ‖F (n + N) w‖ ≤ 4 / ((n + N : ℕ) : ℝ) ^ 2 :=
    fun n w hw => (tail_bound (by rw [mem_ball_iff_norm] at hw; exact hw.le) hN n).2
  exact ⟨continuousOn_tsum (fun n => (hF n).continuousOn) (summ_u N) hb,
    Complex.differentiableOn_tsum_of_summable_norm (summ_u N) hF Metric.isOpen_ball hb⟩


lemma F_cont {n : ℕ} {z0 : ℂ} (h : z0 - n ≠ 0) : ContinuousAt (F n) z0 := by
  unfold F
  have := h
  fun_prop (disch := simpa using this)

lemma F_diff {n : ℕ} {z0 : ℂ} (h : z0 - n ≠ 0) : DifferentiableAt ℂ (F n) z0 := by
  unfold F
  have := h
  fun_prop (disch := simpa using this)

lemma cont_sum {z0 : ℂ} (s : Finset ℕ) (h : ∀ n ∈ s, ContinuousAt (F n) z0) :
    ContinuousAt (fun w => ∑ n ∈ s, F n w) z0 := tendsto_finsetSum _ h

lemma f_cont {z0 : ℂ} (h : ∀ n : ℕ, z0 - n ≠ 0) : ContinuousAt f z0 := by
  have hT := (T_on z0 le_rfl).1.continuousAt (Metric.ball_mem_nhds z0 one_pos)
  have : f = fun w => ∑ n ∈ Finset.range (N0 z0), F n w + T (N0 z0) w := funext (f_split · _)
  rw [this]
  exact (cont_sum _ (fun n _ => F_cont (h n))).add hT

lemma f_diff {z0 : ℂ} (h : ∀ n : ℕ, z0 - n ≠ 0) : DifferentiableAt ℂ f z0 := by
  have hT := (T_on z0 le_rfl).2.differentiableAt (Metric.ball_mem_nhds z0 one_pos)
  have : f = fun w => ∑ n ∈ Finset.range (N0 z0), F n w + T (N0 z0) w := funext (f_split · _)
  rw [this]
  exact (DifferentiableAt.fun_sum (fun n _ => F_diff (h n))).add hT

lemma f_decomp (n : ℕ) : ContinuousAt (fun w => f w - F n w) (n : ℂ) := by
  set N := max (N0 (n : ℂ)) (n + 1) with hN
  have hT := (T_on (n : ℂ) (N := N) (le_max_left _ _)).1.continuousAt (Metric.ball_mem_nhds _ one_pos)
  have hmem : n ∈ Finset.range N := Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
  have : (fun w => f w - F n w) = fun w => ∑ m ∈ (Finset.range N).erase n, F m w + T N w := by
    funext w
    rw [f_split w N, ← Finset.add_sum_erase _ _ hmem]
    ring
  rw [this]
  refine ContinuousAt.add (cont_sum _ (fun m hm => F_cont ?_)) hT
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  intro h
  apply hmn
  have : (n : ℂ) = m := by linear_combination h
  exact_mod_cast this.symm

lemma f_real_ne_zero {x : ℝ} (h : ∀ n : ℕ, x ≠ n) : f (x : ℂ) ≠ 0 := by
  have hF : ∀ n : ℕ, F n (x : ℂ) = ((1 / (x - n) ^ 2 : ℝ) : ℂ) := by
    intro n; unfold F; push_cast; rfl
  have hs : Summable (fun n : ℕ => (1 / (x - n) ^ 2 : ℝ)) := by
    have := summ_F (x : ℂ)
    simp_rw [hF] at this
    exact Complex.summable_ofReal.1 this
  have : f (x : ℂ) = ((∑' n : ℕ, (1 / (x - n) ^ 2 : ℝ) : ℝ) : ℂ) := by
    unfold f
    simp_rw [hF]
    exact (Complex.ofReal_tsum _).symm
  rw [this]
  norm_cast
  have h0 : x - (0 : ℕ) ≠ 0 := by have := h 0; simpa [sub_ne_zero] using this
  refine (hs.tsum_pos (fun n => by positivity) 0 ?_).ne'
  have : 0 < (x - (0 : ℕ)) ^ 2 := by positivity
  positivity


open OMA.S_mo_396186 in
lemma f_bound {z : ℂ} (hz : 1 ≤ z.im) :
    ‖f z‖ ≤ 2 * ‖z‖ + 3 + ∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  set K := ∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2 with hK
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  set N := N0 z with hN
  have hNle : (N : ℝ) < 2 * ‖z‖ + 3 := by
    have := Nat.ceil_lt_add_one (a := 2 * (‖z‖ + 1)) (by positivity)
    unfold N0 at hN
    rw [hN]; linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ 2 * (‖z‖ + 1) := by linarith
    have h2 := (Nat.le_ceil _ : 2 * (‖z‖ + 1) ≤ ⌈2 * (‖z‖ + 1)⌉₊)
    have : (0 : ℝ) < N := by unfold N0 at hN; rw [hN]; linarith
    exact_mod_cast this
  rw [f_split z N]
  have h1 : ‖∑ n ∈ Finset.range N, F n z‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.range N, ‖F n z‖ ≤ 1 := by
      intro n _
      unfold F
      rw [norm_div, norm_one, norm_pow]
      have : 1 ≤ ‖z - n‖ := by
        have := Complex.abs_im_le_norm (z - n)
        simp at this
        rw [abs_of_nonneg (by linarith)] at this
        linarith
      rw [div_le_one (by positivity)]
      nlinarith
    calc ∑ n ∈ Finset.range N, ‖F n z‖ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum this
      _ = N := by simp
  have h2 : ‖T N z‖ ≤ K := by
    unfold T
    have hb := fun n : ℕ => (tail_bound (z0 := z) (w := z) (by simp) (le_refl _) n).2
    have hsn : Summable (fun n : ℕ => ‖F (n + N) z‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb (summ_u N)
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine (hsn.tsum_le_tsum hb (summ_u N)).trans ?_
    refine (summ_u N).tsum_le_tsum (fun n => ?_) (summ_u 1)
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hN1 n
    gcongr
  calc ‖∑ n ∈ Finset.range N, F n z + T N z‖ ≤ ‖∑ n ∈ Finset.range N, F n z‖ + ‖T N z‖ := norm_add_le _ _
    _ ≤ 2 * ‖z‖ + 3 + K := by linarith

open OMA.S_mo_396186 in
lemma growth : ∃ C : ℝ, 0 < C ∧ Tendsto (fun z : ℂ => f z / z ^ (C : ℂ))
        (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
          Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  refine ⟨2, two_pos, ?_⟩
  set K := ∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2 with hK
  set L : Filter ℂ := Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ Filter.principal {z : ℂ | 1 ≤ z.im} with hL
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) L atTop :=
    (tendsto_comap (f := fun z : ℂ => ‖z‖)).mono_left inf_le_left
  have him : ∀ᶠ z in L, 1 ≤ z.im :=
    (eventually_principal.2 (fun z hz => hz)).filter_mono inf_le_right
  have hge : ∀ᶠ z in L, 1 ≤ ‖z‖ := hnorm.eventually_ge_atTop 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun r : ℝ => 2 * r⁻¹ + (3 + K) * (r ^ 2)⁻¹) atTop (𝓝 (2 * 0 + (3 + K) * 0)) :=
    (tendsto_inv_atTop_zero.const_mul 2).add
      ((tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (n := 2) (by norm_num))).const_mul _)
  simp only [mul_zero, add_zero] at hg
  refine squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) ?_ (hg.comp hnorm)
  filter_upwards [him, hge] with z hz1 hz2
  have hzp : 0 < ‖z‖ := by linarith
  have e : ‖f z / z ^ ((2 : ℝ) : ℂ)‖ = ‖f z‖ / ‖z‖ ^ 2 := by
    rw [norm_div, Complex.norm_cpow_real, Real.rpow_two]
  rw [e]
  simp only [Function.comp]
  have hb := f_bound hz1
  rw [div_le_iff₀ (by positivity)]
  have : (2 * ‖z‖⁻¹ + (3 + K) * (‖z‖ ^ 2)⁻¹) * ‖z‖ ^ 2 = 2 * ‖z‖ + (3 + K) := by
    field_simp
  rw [this]
  linarith

open OMA.S_mo_396186 in
lemma nebot (x : ℝ) : (𝓝[upper] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show 0 < (((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I)).im
    simp; linarith
  · rw [dist_eq_norm]
    have : (x : ℂ) - ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) = -(((ε / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [this, norm_neg, norm_mul, Complex.norm_I]
    simp [abs_of_pos hε]; linarith

lemma aux_zero {l : Filter ℂ} {A B r : ℂ → ℝ} {a b : ℝ} {s : ℝ} (hs : 0 < s)
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) (hr : Tendsto r l (𝓝 0))
    (hr0 : ∀ᶠ z in l, 0 < r z) (h : ∀ᶠ z in l, A z = B z * r z ^ s) [l.NeBot] : a = 0 := by
  have h1 : Tendsto (fun z => B z * r z ^ s) l (𝓝 (b * 0)) := by
    refine hB.mul ?_
    have := ((Real.continuous_rpow_const hs.le).tendsto 0).comp hr
    simpa [Function.comp_def, Real.zero_rpow hs.ne'] using this
  have h2 : Tendsto A l (𝓝 (b * 0)) := h1.congr' (h.mono fun z hz => hz.symm)
  simpa using tendsto_nhds_unique hA h2

open OMA.S_mo_396186 in
lemma uniq (g : ℂ → ℂ) (x : ℝ) {m t : ℝ} (hm : hasOrder g x m) (ht : hasOrder g x t) : t = m := by
  have := nebot x
  obtain ⟨b, hb, hbt⟩ := ht
  obtain ⟨b', hb', hbm⟩ := hm
  by_contra hne
  have hr : Tendsto (fun z : ℂ => ‖z - (x : ℂ)‖) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    have : Tendsto (fun z : ℂ => ‖z - (x : ℂ)‖) (𝓝 (x : ℂ)) (𝓝 ‖(x : ℂ) - x‖) :=
      ((continuous_id.sub continuous_const).norm.tendsto _)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hr0 : ∀ᶠ z in 𝓝[upper] (x : ℂ), 0 < ‖z - (x : ℂ)‖ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    apply norm_pos_iff.2
    intro h
    have : z.im = 0 := by
      have := congrArg Complex.im h; simpa using this
    have hz' : 0 < z.im := hz
    linarith
  have hAt := (hbt.norm)
  have hBm := (hbm.norm)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- t < m : A = B * r^(m-t)... here A is the t-quotient
    have := aux_zero (A := fun z => ‖g z / (z - (x : ℂ)) ^ (t : ℂ)‖)
      (B := fun z => ‖g z / (z - (x : ℂ)) ^ (m : ℂ)‖) (r := fun z => ‖z - (x : ℂ)‖)
      (s := m - t) (by linarith) hAt hBm hr hr0 ?_
    · exact hb (by simpa using this)
    · filter_upwards [hr0] with z hz
      simp only [norm_div, Complex.norm_cpow_real]
      rw [Real.rpow_sub hz]; field_simp
  · have := aux_zero (A := fun z => ‖g z / (z - (x : ℂ)) ^ (m : ℂ)‖)
      (B := fun z => ‖g z / (z - (x : ℂ)) ^ (t : ℂ)‖) (r := fun z => ‖z - (x : ℂ)‖)
      (s := t - m) (by linarith) hBm hAt hr hr0 ?_
    · exact hb' (by simpa using this)
    · filter_upwards [hr0] with z hz
      simp only [norm_div, Complex.norm_cpow_real]
      rw [Real.rpow_sub hz]; field_simp


abbrev U : Set ℂ := OMA.S_mo_396186.upper

lemma upper_ne {z : ℂ} (hz : z ∈ U) (x : ℝ) : z - (x : ℂ) ≠ 0 := by
  intro h
  have : z.im = 0 := by
    have := congrArg Complex.im h; simpa using this
  have hz' : 0 < z.im := hz
  linarith

lemma ord_nat (n : ℕ) : OMA.S_mo_396186.hasOrder f (n : ℝ) (((-2 : ℤ) : ℝ)) := by
  refine ⟨1, one_ne_zero, ?_⟩
  have hc := f_decomp n
  have a1 : Tendsto (fun z : ℂ => f z - F n z) (𝓝 (n : ℂ)) (𝓝 (f n - F n n)) := hc.tendsto
  have a2 : Tendsto (fun z : ℂ => (z - n) ^ 2) (𝓝 (n : ℂ)) (𝓝 (((n : ℂ) - n) ^ 2)) :=
    ((continuous_id.sub continuous_const).pow 2).tendsto _
  have h2 : Tendsto (fun z : ℂ => (f z - F n z) * (z - n) ^ 2) (𝓝 (n : ℂ)) (𝓝 0) := by
    simpa using a1.mul a2
  have h3 : Tendsto (fun z : ℂ => 1 + (f z - F n z) * (z - n) ^ 2) (𝓝[U] (n : ℂ)) (𝓝 1) := by
    simpa using (h2.mono_left nhdsWithin_le_nhds).const_add 1
  push_cast
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - (n : ℂ) ≠ 0 := by simpa using upper_ne hz (n : ℝ)
  have : (z - (n : ℂ)) ^ ((-2 : ℂ)) = ((z - n) ^ 2)⁻¹ := by
    rw [Complex.cpow_neg]; norm_cast
  rw [this]
  unfold F
  field_simp
  ring

lemma ord_other {x : ℝ} (h : ∀ n : ℕ, x ≠ n) : OMA.S_mo_396186.hasOrder f x ((0 : ℤ) : ℝ) := by
  have hne : ∀ n : ℕ, (x : ℂ) - n ≠ 0 := by
    intro n hn
    apply h n
    have : (x : ℂ) = n := by linear_combination hn
    exact_mod_cast this
  refine ⟨f x, f_real_ne_zero h, ?_⟩
  simpa using (f_cont hne).tendsto.mono_left nhdsWithin_le_nhds

lemma pole_nat (n : ℕ) : OMA.S_mo_396186.poleData f (n : ℝ) 1 0 := by
  refine ⟨fun j => if j = 0 then 1 else 0, by simp, by simp, ?_⟩
  have hc := f_decomp n
  have a1 : Tendsto (fun z : ℂ => f z - F n z) (𝓝 (n : ℂ)) (𝓝 (f n - F n n)) := hc.tendsto
  have a2 : Tendsto (fun z : ℂ => (z - n)) (𝓝 (n : ℂ)) (𝓝 ((n : ℂ) - n)) :=
    ((continuous_id.sub continuous_const)).tendsto _
  have h2 : Tendsto (fun z : ℂ => (z - n) * (f z - F n z)) (𝓝 (n : ℂ)) (𝓝 0) := by
    simpa using a2.mul a1
  push_cast
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - (n : ℂ) ≠ 0 := by simpa using upper_ne hz (n : ℝ)
  simp [Finset.sum_range_succ]
  unfold F
  field_simp

lemma not_pole {x : ℝ} (h : ∀ n : ℕ, x ≠ n) : ¬ OMA.S_mo_396186.poleData f x 1 0 := by
  rintro ⟨b, hb0, hb1, ht⟩
  have hnb := nebot x
  have hne : ∀ n : ℕ, (x : ℂ) - n ≠ 0 := by
    intro n hn
    apply h n
    have : (x : ℂ) = n := by linear_combination hn
    exact_mod_cast this
  have hc := f_cont hne
  have a1 : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) :=
    ((continuous_id.sub continuous_const)).tendsto _
  have a1' : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[U] (x : ℂ)) (𝓝 0) := by
    simpa using a1.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℂ => (z - (x : ℂ)) * f z) (𝓝[U] (x : ℂ)) (𝓝 0) := by
    have := a1.mul hc.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun z : ℂ => b 0 / (z - (x : ℂ))) (𝓝[U] (x : ℂ)) (𝓝 0) := by
    have := h2.sub ht
    simp only [sub_zero] at this
    refine this.congr' ?_
    filter_upwards with z
    simp [Finset.sum_range_succ, hb1]
  have h4 : Tendsto (fun z : ℂ => b 0 / (z - (x : ℂ)) * (z - (x : ℂ))) (𝓝[U] (x : ℂ)) (𝓝 (0 * 0)) :=
    h3.mul a1'
  have h5 : Tendsto (fun z : ℂ => b 0 / (z - (x : ℂ)) * (z - (x : ℂ))) (𝓝[U] (x : ℂ)) (𝓝 (b 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have := upper_ne hz x
    field_simp
  exact hb0 (by simpa using tendsto_nhds_unique h5 h4)

end OMA.P396186

theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro H
  have hd : DifferentiableOn ℂ OMA.P396186.f OMA.S_mo_396186.upper := by
    intro z hz
    refine (OMA.P396186.f_diff (fun n => ?_)).differentiableWithinAt
    simpa using OMA.P396186.upper_ne hz (n : ℝ)
  have ho : ∀ x : ℝ, ∃ m : ℤ, OMA.S_mo_396186.hasOrder OMA.P396186.f x (m : ℝ) ∧
      ∀ t : ℝ, OMA.S_mo_396186.hasOrder OMA.P396186.f x t → t = (m : ℝ) := by
    intro x
    by_cases h : ∃ n : ℕ, x = n
    · obtain ⟨n, rfl⟩ := h
      exact ⟨-2, OMA.P396186.ord_nat n, fun t ht => OMA.P396186.uniq _ _ (OMA.P396186.ord_nat n) ht⟩
    · push Not at h
      exact ⟨0, OMA.P396186.ord_other h, fun t ht => OMA.P396186.uniq _ _ (OMA.P396186.ord_other h) ht⟩
  have := H OMA.P396186.f hd ho OMA.P396186.growth 1 0 (fun n => OMA.P396186.pole_nat n) (-1) (by norm_num)
  refine OMA.P396186.not_pole (x := (((-1 : ℤ)) : ℝ)) (fun n hn => ?_) (by simpa using this)
  have : ((n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast at hn ⊢; linarith
  have := Int.cast_injective this
  omega
