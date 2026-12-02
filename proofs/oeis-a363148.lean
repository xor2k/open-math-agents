import OMAStatements.S_oeis_a363148

open Filter Topology
open OMA.S_oeis_a363148

namespace OMA.OeisA363148

private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^2

private noncomputable def term (p n : ℕ) : ℝ := chi p (n + 1) * weight n

private noncomputable def series (p : ℕ) : ℝ := ∑' n : ℕ, term p n

private theorem abs_term_le (p n : ℕ) : |term p n| ≤ weight n := by
  have hw : 0 ≤ weight n := by unfold weight; positivity
  unfold term
  rw [abs_mul, abs_of_nonneg hw]
  unfold chi
  rcases jacobiSym.trichotomy ((n + 1 : ℕ) : ℤ) p with h | h | h <;> rw [h] <;> simp [hw]

private theorem summable_term (p : ℕ) : Summable (term p) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hw : Summable weight := by
    change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  exact hw.of_norm_bounded (fun n => by simpa [Real.norm_eq_abs] using abs_term_le p n)

-- The tail after N terms is bounded by the telescoping sum of 1/k - 1/(k+1).
private theorem tail_bound (p N : ℕ) (hN : 0 < N) :
    |series p - ∑ n ∈ Finset.range N, term p n| ≤ 1 / (N : ℝ) := by
  have hterm (i : ℕ) : |term p (i + N)| ≤ 1 / ((i + N : ℕ) : ℝ) -
      1 / ((i + 1 + N : ℕ) : ℝ) := by
    refine (abs_term_le p (i + N)).trans ?_
    have hx : 0 < ((i + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < i + N by omega)
    let x : ℝ := ↑(i + N)
    change 0 < x at hx
    rw [show (↑(i + 1 + N) : ℝ) = x + 1 by push_cast [x]; ring]
    calc
      weight (i + N) = 1 / (x + 1)^2 := rfl
      _ ≤ 1 / (x * (x + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ = 1 / x - 1 / (x + 1) := by
        field_simp
        ring
  have hpartial (m : ℕ) : |∑ i ∈ Finset.range m, term p (i + N)| ≤ 1 / (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, |term p (i + N)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, (1 / ((i + N : ℕ) : ℝ) - 1 / ((i + 1 + N : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = 1 / (N : ℝ) - 1 / ((m + N : ℕ) : ℝ) := by
        simpa using Finset.sum_range_sub' (fun i : ℕ => 1 / ((i + N : ℕ) : ℝ)) m
      _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)
  have ht := ((summable_nat_add_iff N).2 (summable_term p)).hasSum.tendsto_sum_nat
  have h := le_of_tendsto ht.abs (Eventually.of_forall hpartial)
  have hs := (summable_term p).sum_add_tsum_nat_add N
  unfold series
  rw [← hs, add_sub_cancel_left]
  exact h

private theorem series_bounds (p : ℕ) : 1 / 4 ≤ series p ∧ series p ≤ 2 := by
  have ht := abs_le.mp (tail_bound p 2 (by decide))
  have h1 := abs_le.mp (abs_term_le p 1)
  have hzero : term p 0 = 1 := by norm_num [term, weight, chi, jacobiSym.one_left]
  rw [Finset.sum_range_succ, Finset.sum_range_one, hzero] at ht
  norm_num [weight] at h1 ht
  constructor <;> linarith [ht.1, ht.2, h1.1, h1.2]

private noncomputable def scale : ℝ := 96 * Real.pi ^ 2

private theorem scale_pos : 0 < scale := by unfold scale; positivity

private theorem mainTerm_eq (p : ℕ) : mainTerm p = series p / scale := by
  unfold mainTerm series scale
  congr 1
  apply tsum_congr
  intro n
  simp [term, weight, div_eq_mul_inv]

private def fullModulus : ℕ := 24 * (30 : ℕ).factorial

private theorem series_large {p : ℕ} (h : p ≡ 1 [MOD fullModulus]) :
    (∑ n ∈ Finset.range 30, weight n) - 1 / 30 ≤ series p := by
  have hodd : Odd p := Nat.odd_iff.mpr (by
    have h2 := h.of_dvd (show 2 ∣ fullModulus from dvd_mul_of_dvd_left (by decide) _)
    exact h2)
  have hsum : ∑ n ∈ Finset.range 30, term p n = ∑ n ∈ Finset.range 30, weight n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n + 1 ≤ 30 := by simpa [Finset.mem_range, Nat.succ_le_iff] using hn
    have hd : 4 * (n + 1) ∣ fullModulus := by
      exact Nat.mul_dvd_mul (show 4 ∣ 24 by decide) (Nat.dvd_factorial (by omega) hn')
    have hm : p % (4 * (n + 1)) = 1 := calc
      _ = 1 % (4 * (n + 1)) := h.of_dvd hd
      _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hj : jacobiSym ((n + 1 : ℕ) : ℤ) p = 1 := by
      rw [jacobiSym.mod_right' _ hodd, hm, jacobiSym.one_right]
    unfold term chi
    rw [hj, Int.cast_one, one_mul]
  have ht := (abs_le.mp (tail_bound p 30 (by decide))).1
  rw [hsum] at ht
  norm_num at ht
  linarith

private theorem series_small {p : ℕ} (h : p ≡ 97 [MOD 120]) :
    series p ≤ (∑ n ∈ Finset.range 30, weight n) - 2 / 25 + 1 / 30 := by
  have hodd : Odd p := Nat.odd_iff.mpr (h.of_dvd (show 2 ∣ 120 by decide))
  have hm : p % 20 = 17 := h.of_dvd (show 20 ∣ 120 by decide)
  have hj : jacobiSym 5 p = -1 := by
    have hj' := jacobiSym.mod_right' 5 hodd
    norm_num at hj'
    rw [hj', hm]
    norm_num
  have h4 : term p 4 = -(1 / 25 : ℝ) := by norm_num [term, chi, weight, hj]
  have hw4 : weight 4 = 1 / 25 := by norm_num [weight]
  have hsum : ∑ n ∈ Finset.range 30, term p n ≤
      (∑ n ∈ Finset.range 30, weight n) - 2 / 25 := by
    have hle : ∑ n ∈ (Finset.range 30).erase 4, term p n ≤
        ∑ n ∈ (Finset.range 30).erase 4, weight n :=
      Finset.sum_le_sum (fun n _ => (le_abs_self _).trans (abs_term_le p n))
    have hmem : 4 ∈ Finset.range 30 := by decide
    have ha := Finset.sum_erase_add _ (term p) hmem
    have hb := Finset.sum_erase_add _ weight hmem
    rw [h4] at ha
    rw [hw4] at hb
    linarith
  have ht := (abs_le.mp (tail_bound p 30 (by decide))).2
  norm_num at ht
  linarith

-- The box used to enumerate forms already gives a linear bound in the discriminant.
private theorem classNumber_le (D : ℕ) : classNumber D ≤ 3 * D := by
  classical
  unfold classNumber
  calc
    _ ≤ ((Finset.range D.sqrt) ×ˢ (Finset.range (2 * D.sqrt + 1))).card :=
      Finset.card_filter_le _ _
    _ = D.sqrt * (2 * D.sqrt + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ = 2 * (D.sqrt * D.sqrt) + D.sqrt := by ring
    _ ≤ 3 * D := by
      have := Nat.sqrt_le D
      have := Nat.sqrt_le_self D
      omega

private theorem abs_correction_le (p : ℕ) : |correction p| ≤ 2 * (p : ℝ) := by
  have h4 : (classNumber (4 * p) : ℝ) ≤ 3 * (4 * (p : ℝ)) := by
    exact_mod_cast classNumber_le (4 * p)
  have h3 : (classNumber (3 * p) : ℝ) ≤ 3 * (3 * (p : ℝ)) := by
    exact_mod_cast classNumber_le (3 * p)
  have hf : (((p + 19) / 24 : ℕ) : ℝ) ≤ p := by
    exact_mod_cast (show (p + 19) / 24 ≤ p by omega)
  have hn4 : (0 : ℝ) ≤ (classNumber (4 * p) : ℝ) := by positivity
  have hn3 : (0 : ℝ) ≤ (classNumber (3 * p) : ℝ) := by positivity
  have hnf : (0 : ℝ) ≤ (((p + 19) / 24 : ℕ) : ℝ) := by positivity
  unfold correction
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def scaledCorrection (p : ℕ) : ℝ :=
  correction p / (p : ℝ) ^ (3 / 2 : ℝ)

private noncomputable def normalized (p : ℕ) : ℝ := count p / (p : ℝ) ^ (3 / 2 : ℝ)

private theorem tendsto_scaledCorrection : Tendsto scaledCorrection atTop (𝓝 0) := by
  have hpow : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun p : ℕ => 2 * (p : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hx : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hprod : (p : ℝ) ^ (-(1 / 2) : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) = p := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [Real.norm_eq_abs, scaledCorrection, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
  rw [mul_assoc, hprod]
  exact abs_correction_le p

private theorem normalized_eq {p : ℕ} (hp : 0 < p) :
    normalized p = series p / scale + scaledCorrection p := by
  have hx : 0 < (p : ℝ) := by exact_mod_cast hp
  unfold normalized count scaledCorrection
  rw [mainTerm_eq, add_div]
  congr 1
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (3 / 2)), scale_pos.ne']

private theorem eventually_normalized_bounds :
    ∀ᶠ p in atTop, 1 / 8 / scale ≤ normalized p ∧ normalized p ≤ 3 / scale := by
  have hm : 0 < 1 / 8 / scale := div_pos (by norm_num) scale_pos
  have hl := (tendsto_order.mp tendsto_scaledCorrection).1 _ (neg_neg_of_pos hm)
  have hu := (tendsto_order.mp tendsto_scaledCorrection).2 _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ), hl, hu] with p hp hlp hup
  have hlo := div_le_div_of_nonneg_right (series_bounds p).1 scale_pos.le
  have hhi := div_le_div_of_nonneg_right (series_bounds p).2 scale_pos.le
  rw [normalized_eq (show 0 < p by omega)]
  constructor
  · calc
      _ = 1 / 4 / scale + -(1 / 8 / scale) := by ring
      _ ≤ _ := add_le_add hlo hlp.le
  · calc
      _ ≤ 2 / scale + 1 / 8 / scale := add_le_add hhi hup.le
      _ = (17 / 8) / scale := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) scale_pos.le

private def progression (q r : ℕ) : Filter ℕ :=
  atTop ⊓ 𝓟 {p | p.Prime ∧ p ≡ r [MOD q]}

private theorem progression_neBot {q r : ℕ} (hq : q ≠ 0) (hr : r.Coprime q) :
    (progression q r).NeBot :=
  frequently_iff_neBot.mp (Nat.frequently_atTop_prime_and_modEq hq hr)

private theorem progression_atTop (q r : ℕ) : progression q r ≤ atTop := inf_le_left

private theorem eventually_progression (q r : ℕ) :
    ∀ᶠ p in progression q r, p.Prime ∧ p ≡ r [MOD q] :=
  (eventually_principal.mpr fun _ hp => hp).filter_mono inf_le_right

private theorem eventually_mod24 {q r : ℕ} (hq : 24 ∣ q) (hr : r % 24 = 1) :
    ∀ᶠ p in progression q r, p % 24 = 1 :=
  (eventually_progression q r).mono fun p hp => calc
    p % 24 = r % 24 := hp.2.of_dvd hq
    _ = 1 := hr

private theorem progression_eligible {q r : ℕ} (hq : 24 ∣ q) (hr : r % 24 = 1) :
    progression q r ≤ atTop ⊓ 𝓟 eligible := by
  refine le_inf (progression_atTop q r) (le_principal_iff.mpr ?_)
  have htop := progression_atTop q r
  filter_upwards [eventually_progression q r, eventually_mod24 hq hr,
    (eventually_ge_atTop (6 : ℕ)).filter_mono htop, eventually_normalized_bounds.filter_mono htop]
    with p hp hm hp6 hb
  have h4 : p % 4 = 1 := calc
    _ = p % 24 % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)).symm
    _ = 1 := by rw [hm]
  have hnorm : 0 < normalized p := lt_of_lt_of_le (div_pos (by norm_num) scale_pos) hb.1
  have hx : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 < count p := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx _)).mp hnorm
  exact ⟨hp.1, by omega, h4, hc⟩

private noncomputable def ratio (c d : ℝ) (p : ℕ) : ℝ := count p / (c * (p : ℝ)^d)

private theorem ratio_on_progression {c : ℕ → ℝ} {d : ℝ} {q r : ℕ}
    (hq : 24 ∣ q) (hr : r % 24 = 1)
    (h : Tendsto (fun p : ℕ => count p / (c (p % 24) * (p : ℝ)^d))
      (atTop ⊓ 𝓟 eligible) (𝓝 1)) :
    Tendsto (ratio (c 1) d) (progression q r) (𝓝 1) := by
  apply (h.mono_left (progression_eligible hq hr)).congr'
  filter_upwards [eventually_mod24 hq hr] with p hp
  simp [hp, ratio]

private theorem normalized_factor {l : Filter ℕ} (hl : l ≤ atTop) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    (fun p : ℕ => (p : ℝ) ^ (d - 3 / 2) * (c * ratio c d p)) =ᶠ[l] normalized := by
  filter_upwards [(eventually_ge_atTop (1 : ℕ)).filter_mono hl] with p hp
  have hx : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  dsimp [ratio, normalized]
  rw [Real.rpow_sub hx]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hx d).ne',
    (Real.rpow_pos_of_pos hx (3 / 2)).ne']

-- A positive finite limit for the ratio forces the power 3/2.
private theorem exponent_eq {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {c d : ℝ} (hc : 0 < c)
    (h : Tendsto (ratio c d) l (𝓝 1)) : d = 3 / 2 := by
  have hscaled : Tendsto (fun p => c * ratio c d p) l (𝓝 c) := by
    simpa using h.const_mul c
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left hl
  have hb := eventually_normalized_bounds.filter_mono hl
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hd | hd
  · have hpow : Tendsto (fun p : ℕ => (p : ℝ) ^ (d - 3 / 2)) l (𝓝 0) := by
      rw [show d - 3 / 2 = -(3 / 2 - d) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp hcast
    have ht : Tendsto normalized l (𝓝 0) := by
      simpa using (hpow.mul hscaled).congr' (normalized_factor hl hc d)
    have := ge_of_tendsto ht (hb.mono fun _ hp => hp.1)
    exact (not_le_of_gt (div_pos (by norm_num) scale_pos : 0 < 1 / 8 / scale)) this
  · have hpow : Tendsto (fun p : ℕ => (p : ℝ) ^ (d - 3 / 2)) l atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hd)).comp hcast
    have ht := (hpow.atTop_mul_pos hc hscaled).congr' (normalized_factor hl hc d)
    have hh := (tendsto_atTop.mp ht (3 / scale + 1)).and hb
    obtain ⟨p, hp, _, hupper⟩ := hh.exists
    linarith

private theorem tendsto_series {l : Filter ℕ} (hl : l ≤ atTop) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (ratio c (3 / 2)) l (𝓝 1)) : Tendsto series l (𝓝 (scale * c)) := by
  have heq : (fun p => c * ratio c (3 / 2) p) =ᶠ[l] normalized := by
    simpa only [sub_self, Real.rpow_zero, one_mul] using normalized_factor hl hc (3 / 2)
  have hn : Tendsto normalized l (𝓝 c) := by simpa using (h.const_mul c).congr' heq
  have hz := tendsto_scaledCorrection.mono_left hl
  suffices hh : Tendsto (fun p => scale * (normalized p - scaledCorrection p)) l (𝓝 (scale * c)) by
    apply hh.congr'
    filter_upwards [(eventually_ge_atTop (1 : ℕ)).filter_mono hl] with p hp
    rw [normalized_eq (show 0 < p by omega), add_sub_cancel_right]
    field_simp [scale_pos.ne']
  simpa using (hn.sub hz).const_mul scale

end OMA.OeisA363148

open OMA.OeisA363148 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363148.main) := by
  rintro ⟨d, c, hc, h⟩
  have hc1 : 0 < c 1 := hc 1 (by decide)
  have hq : 24 ∣ fullModulus := dvd_mul_right _ _
  have hq0 : fullModulus ≠ 0 := by unfold fullModulus; positivity
  have : (progression fullModulus 1).NeBot := progression_neBot hq0 (by simp)
  have : (progression 120 97).NeBot := progression_neBot (by decide) (by decide)
  have hlarge := ratio_on_progression hq (by decide : 1 % 24 = 1) h
  have hsmall := ratio_on_progression (by decide : 24 ∣ 120) (by decide : 97 % 24 = 1) h
  obtain rfl := exponent_eq (progression_atTop fullModulus 1) hc1 hlarge
  have hlimLarge := tendsto_series (progression_atTop fullModulus 1) hc1 hlarge
  have hlimSmall := tendsto_series (progression_atTop 120 97) hc1 hsmall
  have hlo := ge_of_tendsto hlimLarge ((eventually_progression fullModulus 1).mono
    (fun _ hp => series_large hp.2))
  have hhi := le_of_tendsto hlimSmall ((eventually_progression 120 97).mono
    (fun _ hp => series_small hp.2))
  linarith
