import OMAStatements.S_mo_195442

open OMA.S_mo_195442

namespace OMA.Mo195442Proof

lemma choose_sum (w b N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (w.choose k : ℝ) * (b.choose (N - k) : ℝ)) =
      ((w + b).choose N : ℝ) := by
  have h := Nat.add_choose_eq w b N
  rw [Finset.Nat.antidiagonal_eq_map, Finset.sum_map] at h
  change (w + b).choose N =
    ∑ k ∈ Finset.range (N + 1), w.choose k * b.choose (N - k) at h
  exact_mod_cast h.symm

lemma average_const {w b N : ℕ} (hN : N ≤ w + b) (c : ℝ) :
    average w b N (fun _ => c) = c := by
  have hc : ((w + b).choose N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hN).ne'
  have hm : (∑ k ∈ Finset.range (N + 1), mass w b N k) = 1 := by
    simp only [mass, div_eq_mul_inv]
    rw [← Finset.sum_mul, choose_sum, mul_inv_cancel₀ hc]
  unfold average
  rw [← Finset.sum_mul, hm, one_mul]

lemma average_sub (w b N : ℕ) (f g : ℕ → ℝ) :
    average w b N (fun k => f k - g k) = average w b N f - average w b N g := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

lemma average_mul (w b N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    average w b N (fun k => c * f k) = c * average w b N f := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma average_mono_support {w N z : ℕ} (hz : z ≤ N) {f g : ℕ → ℝ}
    (h : ∀ k, z ≤ k → k ≤ w → f k ≤ g k) :
    average w (N - z) N f ≤ average w (N - z) N g := by
  unfold average
  apply Finset.sum_le_sum
  intro k hk
  have hkN : k < N + 1 := Finset.mem_range.mp hk
  by_cases hzk : z ≤ k
  · by_cases hkw : k ≤ w
    · exact mul_le_mul_of_nonneg_left (h k hzk hkw) (by unfold mass; positivity)
    · have he : w.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [mass, he]
  · have he : (N - z).choose (N - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [mass, he]

noncomputable def shiftCoeff (w b N : ℕ) : ℝ :=
  ((w : ℝ) + (b : ℝ) + 1) / ((N : ℝ) + 1) / ((w : ℝ) + 1)

lemma mass_shift {w b N : ℕ} (hN : N ≤ w + b) (k : ℕ) :
    mass w b N k * (1 / ((k : ℝ) + 1)) =
      shiftCoeff w b N * mass (w + 1) b (N + 1) (k + 1) := by
  have hN' : N + 1 ≤ w + 1 + b := by omega
  have hc : 0 < ((w + b).choose N : ℝ) := by
    exact_mod_cast (Nat.choose_pos hN)
  have hc' : 0 < ((w + 1 + b).choose (N + 1) : ℝ) := by
    exact_mod_cast (Nat.choose_pos hN')
  have hw :
      (w.choose k : ℝ) / ((k : ℝ) + 1) =
        ((w + 1).choose (k + 1) : ℝ) / ((w : ℝ) + 1) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_one_mul_choose_eq w k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h
  have ht :
      ((w + 1 + b).choose (N + 1) : ℝ) * ((N : ℝ) + 1) =
        ((w : ℝ) + (b : ℝ) + 1) * ((w + b).choose N : ℝ) := by
    rw [show w + 1 + b = w + b + 1 by omega]
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_one_mul_choose_eq (w + b) N)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h.symm
  have hi :
      1 / ((w + b).choose N : ℝ) =
        (((w : ℝ) + (b : ℝ) + 1) / ((N : ℝ) + 1)) /
          ((w + 1 + b).choose (N + 1) : ℝ) := by
    apply (div_eq_div_iff hc.ne' hc'.ne').2
    calc
      1 * ((w + 1 + b).choose (N + 1) : ℝ) =
          (((w : ℝ) + (b : ℝ) + 1) * ((w + b).choose N : ℝ)) /
            ((N : ℝ) + 1) := by
              rw [one_mul]
              exact (eq_div_iff (by positivity)).2 ht
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring
  unfold mass shiftCoeff
  rw [show N + 1 - (k + 1) = N - k by omega]
  calc
    _ = ((w.choose k : ℝ) / ((k : ℝ) + 1)) * (b.choose (N - k) : ℝ) *
        (1 / ((w + b).choose N : ℝ)) := by
          simp only [div_eq_mul_inv, one_mul]
          ring
    _ = _ := by
      rw [hw, hi]
      simp only [div_eq_mul_inv]
      ring

lemma average_shift {w b N : ℕ} (hb : b ≤ N) (hN : N ≤ w + b) (f : ℕ → ℝ) :
    average w b N (fun k => (1 / ((k : ℝ) + 1)) * f (k + 1)) =
      shiftCoeff w b N * average (w + 1) b (N + 1) f := by
  have hz : mass (w + 1) b (N + 1) 0 = 0 := by
    have h : b.choose (N + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [mass, h]
  unfold average
  rw [Finset.sum_range_succ' (fun k => mass (w + 1) b (N + 1) k * f k) (N + 1),
    hz, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (mass w b N k * (1 / ((k : ℝ) + 1))) * f (k + 1) := by ring
    _ = _ := by
      rw [mass_shift hN]
      ring

lemma average_first {w b N : ℕ} (hb : b ≤ N) (hN : N ≤ w + b) :
    average w b N (fun k => 1 / ((k : ℝ) + 1)) = shiftCoeff w b N := by
  have hN' : N + 1 ≤ w + 1 + b := by omega
  simpa only [mul_one, average_const hN'] using average_shift hb hN (fun _ => 1)

noncomputable def factor (A n t j : ℝ) : ℝ :=
  (1 + (A - 1) / (n + j) * t) / (A * t + j)

lemma shiftCoeff_factor (a N z i : ℕ) (hz : z ≤ N) :
    shiftCoeff (a * z + i) (N - z) (N + i) =
      factor (a : ℝ) (N : ℝ) (z : ℝ) ((i : ℝ) + 1) := by
  unfold shiftCoeff factor
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hz]
  rw [show (N : ℝ) + (i : ℝ) + 1 = (N : ℝ) + ((i : ℝ) + 1) by ring,
    show (a : ℝ) * (z : ℝ) + (i : ℝ) + 1 =
      (a : ℝ) * (z : ℝ) + ((i : ℝ) + 1) by ring]
  have hd : (N : ℝ) + ((i : ℝ) + 1) ≠ 0 := by positivity
  have h :
      ((a : ℝ) * (z : ℝ) + (i : ℝ) + ((N : ℝ) - (z : ℝ)) + 1) /
          ((N : ℝ) + ((i : ℝ) + 1)) =
        1 + ((a : ℝ) - 1) / ((N : ℝ) + ((i : ℝ) + 1)) * (z : ℝ) := by
    field_simp [hd] <;> ring
  rw [h]

lemma total_le (a N z : ℕ) (ha : 1 ≤ a) (hz : z ≤ N) :
    N ≤ a * z + (N - z) := by
  have h : z ≤ a * z := by
    simpa only [one_mul] using Nat.mul_le_mul_right z ha
  omega

lemma shifted_moments (a N z : ℕ) (ha : 1 ≤ a) (hz : z ≤ N) :
    average (a * z) (N - z) N (fun k => 1 / ((k : ℝ) + 1)) =
      factor (a : ℝ) (N : ℝ) (z : ℝ) 1 ∧
    average (a * z) (N - z) N
        (fun k => (1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 2))) =
      factor (a : ℝ) (N : ℝ) (z : ℝ) 1 * factor (a : ℝ) (N : ℝ) (z : ℝ) 2 := by
  have hN := total_le a N z ha hz
  have hN' : N + 1 ≤ a * z + 1 + (N - z) := by omega
  have hb : N - z ≤ N := by omega
  have hb' : N - z ≤ N + 1 := by omega
  have hs₁ : shiftCoeff (a * z) (N - z) N = factor (a : ℝ) (N : ℝ) (z : ℝ) 1 := by
    simpa only [Nat.add_zero, Nat.cast_zero, zero_add] using shiftCoeff_factor a N z 0 hz
  have hs₂ : shiftCoeff (a * z + 1) (N - z) (N + 1) =
      factor (a : ℝ) (N : ℝ) (z : ℝ) 2 := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using shiftCoeff_factor a N z 1 hz
  refine ⟨(average_first hb hN).trans hs₁, ?_⟩
  have h := average_shift hb hN (fun k => 1 / ((k : ℝ) + 1))
  rw [average_first hb' hN', hs₁, hs₂] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

lemma div_antitone_den {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) :
    c / y ≤ c / x := by
  apply (le_div_iff₀ hx).2
  calc
    c / y * x = (c * x) / y := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ c := (div_le_iff₀ (hx.trans_le hxy)).2 (mul_le_mul_of_nonneg_left hxy hc)

lemma remainder_bounds (a N z : ℕ) (ha : 1 ≤ a) (hz : z ≤ N)
    {t : ℝ} (ht : 0 < t) (htz : t ≤ (z : ℝ)) :
    let r := reciprocalMean a N z - factor (a : ℝ) (N : ℝ) (z : ℝ) 1 -
      factor (a : ℝ) (N : ℝ) (z : ℝ) 1 * factor (a : ℝ) (N : ℝ) (z : ℝ) 2
    0 ≤ r ∧ r ≤ 2 / (t * t * t) := by
  let f : ℕ → ℝ := fun k =>
    1 / (k : ℝ) - 1 / ((k : ℝ) + 1) -
      (1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 2))
  have hp (k : ℕ) (hk : z ≤ k) : 0 ≤ f k ∧ f k ≤ 2 / (t * t * t) := by
    have hk' : t ≤ (k : ℝ) := htz.trans (by exact_mod_cast hk)
    have hp' : 0 < (k : ℝ) := ht.trans_le hk'
    have he : f k = 2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      dsimp only [f]
      field_simp [hp'.ne', show (k : ℝ) + 1 ≠ 0 by positivity,
        show (k : ℝ) + 2 ≠ 0 by positivity] <;> ring
    rw [he]
    refine ⟨by positivity, div_antitone_den (by norm_num) (by positivity) ?_⟩
    have h₁ : t ≤ (k : ℝ) + 1 := by linarith only [hk']
    have h₂ : t ≤ (k : ℝ) + 2 := by linarith only [hk']
    exact mul_le_mul (mul_le_mul hk' h₁ ht.le hp'.le) h₂ ht.le (by positivity)
  have hN := total_le a N z ha hz
  obtain ⟨hm₁, hm₂⟩ := shifted_moments a N z ha hz
  have hl := average_mono_support (w := a * z) hz (f := fun _ => 0) (g := f)
    (fun k hk _ => (hp k hk).1)
  have hu := average_mono_support (w := a * z) hz (f := f)
    (g := fun _ => 2 / (t * t * t)) (fun k hk _ => (hp k hk).2)
  dsimp only [f] at hl hu
  simp only [average_const hN, average_sub, hm₁, hm₂] at hl hu
  exact ⟨hl, hu⟩

lemma reciprocal_gap {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    0 ≤ 1 / u - 1 / v ∧
    1 / u - 1 / v ≤ 4 * (1 / (u + 1) - 1 / (v + 1)) := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := hu'.trans_le huv
  have hg : 0 ≤ 1 / (u + 1) - 1 / (v + 1) := by
    exact sub_nonneg.mpr (div_antitone_den (by norm_num) (by positivity) (by linarith))
  have hq (s : ℝ) (hs : 1 ≤ s) : (s + 1) / s ≤ 2 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hq' : ((u + 1) / u) * ((v + 1) / v) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) * 2 :=
        mul_le_mul (hq u hu) (hq v (hu.trans huv)) (by positivity) (by norm_num)
      _ = _ := by norm_num
  refine ⟨sub_nonneg.mpr (div_antitone_den (by norm_num) hu' huv), ?_⟩
  calc
    _ = ((u + 1) / u) * ((v + 1) / v) * (1 / (u + 1) - 1 / (v + 1)) := by
      field_simp [hu'.ne', hv'.ne', show u + 1 ≠ 0 by positivity,
        show v + 1 ≠ 0 by positivity] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq' hg

lemma mean_bounds (a N z : ℕ) (ha : 1 ≤ a) (hz : z ≤ N) (hz' : 0 < z) :
    0 ≤ reciprocalMean a N z - 1 / ((a : ℝ) * (z : ℝ)) ∧
    reciprocalMean a N z - 1 / ((a : ℝ) * (z : ℝ)) ≤ 4 / ((N : ℝ) + 1) := by
  let w : ℕ := a * z
  let f : ℕ → ℝ := fun k => 1 / (k : ℝ) - 1 / (w : ℝ)
  let g : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) - 1 / ((w : ℝ) + 1)
  have hp (k : ℕ) (hk : z ≤ k) (hkw : k ≤ w) : 0 ≤ f k ∧ f k ≤ 4 * g k := by
    have hk' : 1 ≤ k := by omega
    exact reciprocal_gap (by exact_mod_cast hk') (by exact_mod_cast hkw)
  have hN : N ≤ w + (N - z) := total_le a N z ha hz
  have hm : average w (N - z) N (fun k => 1 / ((k : ℝ) + 1)) =
      factor (a : ℝ) (N : ℝ) (z : ℝ) 1 := (shifted_moments a N z ha hz).1
  have hl := average_mono_support (w := w) hz (f := fun _ => 0) (g := f)
    (fun k hk hkw => (hp k hk hkw).1)
  have hu := average_mono_support (w := w) hz (f := f) (g := fun k => 4 * g k)
    (fun k hk hkw => (hp k hk hkw).2)
  dsimp only [f, g] at hl hu
  simp only [average_sub, average_mul, average_const hN, hm] at hl hu
  have hw : (w : ℝ) = (a : ℝ) * (z : ℝ) := Nat.cast_mul a z
  rw [hw] at hl hu
  have hd : 0 < (N : ℝ) + 1 := by positivity
  have hd' : 0 < (a : ℝ) * (z : ℝ) + 1 := by positivity
  have he :
      factor (a : ℝ) (N : ℝ) (z : ℝ) 1 - 1 / ((a : ℝ) * (z : ℝ) + 1) =
        (((a : ℝ) - 1) * (z : ℝ) / ((a : ℝ) * (z : ℝ) + 1)) / ((N : ℝ) + 1) := by
    unfold factor
    field_simp [hd.ne', hd'.ne'] <;> ring
  rw [he] at hu
  have hq : ((a : ℝ) - 1) * (z : ℝ) / ((a : ℝ) * (z : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ hd').2 (by nlinarith only [show 0 ≤ (z : ℝ) by positivity])
  have hq' := mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr hd.le)
  refine ⟨hl, ?_⟩
  calc
    _ ≤ 4 * ((((a : ℝ) - 1) * (z : ℝ) / ((a : ℝ) * (z : ℝ) + 1)) /
        ((N : ℝ) + 1)) := hu
    _ ≤ 4 * (1 / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using hq') (by norm_num)
    _ = _ := by simp only [div_eq_mul_inv, one_mul]

lemma factor_bounds {A n t j : ℝ} (hA : 1 ≤ A) (ht : 0 < t) (htn : t ≤ n)
    (hj : 0 < j) : 0 ≤ factor A n t j ∧ factor A n t j ≤ 1 / t := by
  have hA' : 0 < A := by linarith
  have hn : 0 < n + j := by linarith
  have hd : 0 < A * t + j := by positivity
  have hc := div_nonneg (sub_nonneg.mpr hA) hn.le
  have hq : (A - 1) / (n + j) * t ≤ A - 1 := by
    calc
      _ ≤ (A - 1) / (n + j) * (n + j) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ = _ := div_mul_cancel₀ _ hn.ne'
  unfold factor
  refine ⟨div_nonneg (by linarith only [mul_nonneg hc ht.le]) hd.le, ?_⟩
  apply (div_le_iff₀ hd).2
  have hq' : A ≤ (1 / t) * (A * t + j) := by
    calc
      A = (1 / t) * (A * t) := by field_simp [ht.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hj]) (by positivity)
  linarith only [hq, hq']

lemma unit_product {u v w : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    0 ≤ (1 - u) * (1 - v) * (1 - w) ∧
    (1 - u) * (1 - v) * (1 - w) ≤ 1 ∧
    1 - (1 - u) * (1 - v) * (1 - w) ≤ u + v + w := by
  have h₀ : 0 ≤ (1 - u) * (1 - v) :=
    mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hv₁)
  have h₁ : (1 - u) * (1 - v) ≤ 1 := by
    simpa only [mul_one] using
      mul_le_mul (show 1 - u ≤ 1 by linarith) (show 1 - v ≤ 1 by linarith)
        (sub_nonneg.mpr hv₁) (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨mul_nonneg h₀ (sub_nonneg.mpr hw₁), ?_, ?_⟩
  · simpa only [mul_one] using
      mul_le_mul h₁ (show 1 - w ≤ 1 by linarith) (sub_nonneg.mpr hw₁)
        (show (0 : ℝ) ≤ 1 by norm_num)
  · have hv : (1 - u) * v ≤ v := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith) hv₀
    have hw : (1 - u) * (1 - v) * w ≤ w := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hw₀
    nlinarith only [hv, hw]

set_option maxHeartbeats 3000000 in
lemma factor_difference {A n t j : ℝ} (hA : 1 ≤ A) (ht : 0 < t) (htn : t ≤ n)
    (hj : 0 < j) :
    let d := t * (t + 1) * (factor A n t j - factor A n (t + 1) j)
    0 ≤ d ∧ d ≤ 1 / A ∧ 1 / A - d ≤ 3 * j / t := by
  have hA' : 0 < A := by linarith
  have hn : 0 < n + j := by linarith
  have htx : t ≤ A * t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA ht.le
  have hty : t + 1 ≤ A * (t + 1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ t + 1 by linarith)
  have hx : 0 < A * t + j := by positivity
  have hy : 0 < A * (t + 1) + j := by positivity
  let u : ℝ := (j / (n + j)) * ((A - 1) / A)
  let v : ℝ := j / (A * t + j)
  let w : ℝ := j / (A * (t + 1) + j)
  have hq₀ : 0 ≤ (A - 1) / A := div_nonneg (sub_nonneg.mpr hA) hA'.le
  have hq₁ : (A - 1) / A ≤ 1 := (div_le_iff₀ hA').2 (by linarith)
  have hu₀ : 0 ≤ u := mul_nonneg (div_nonneg hj.le hn.le) hq₀
  have hu : u ≤ j / (n + j) := by
    simpa only [u, mul_one] using
      mul_le_mul_of_nonneg_left hq₁ (div_nonneg hj.le hn.le)
  have hu₁ : u ≤ 1 := hu.trans ((div_le_iff₀ hn).2 (by linarith))
  have hv₀ : 0 ≤ v := div_nonneg hj.le hx.le
  have hv₁ : v ≤ 1 := (div_le_iff₀ hx).2 (by linarith only [ht, htx])
  have hw₀ : 0 ≤ w := div_nonneg hj.le hy.le
  have hw₁ : w ≤ 1 := (div_le_iff₀ hy).2 (by linarith only [ht, hty])
  obtain ⟨hp₀, hp₁, hp₂⟩ := unit_product hu₀ hu₁ hv₀ hv₁ hw₀ hw₁
  have hI₀ : 0 ≤ 1 / A := by positivity
  have hI₁ : 1 / A ≤ 1 := (div_le_iff₀ hA').2 (by linarith)
  have he : t * (t + 1) * (factor A n t j - factor A n (t + 1) j) =
      (1 / A) * ((1 - u) * (1 - v) * (1 - w)) := by
    dsimp only [factor, u, v, w]
    field_simp [hA'.ne', hn.ne', hx.ne', hy.ne'] <;> ring
  dsimp only
  rw [he]
  refine ⟨mul_nonneg hI₀ hp₀, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₁ hI₀
  · have hu' : u ≤ j / t := hu.trans (div_antitone_den hj.le ht (by linarith))
    have hv' : v ≤ j / t := div_antitone_den hj.le ht (by linarith)
    have hw' : w ≤ j / t := div_antitone_den hj.le ht (by linarith)
    calc
      _ = (1 / A) * (1 - (1 - u) * (1 - v) * (1 - w)) := by ring
      _ ≤ 1 - (1 - u) * (1 - v) * (1 - w) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hI₁ (sub_nonneg.mpr hp₁)
      _ ≤ u + v + w := hp₂
      _ ≤ j / t + j / t + j / t := add_le_add (add_le_add hu' hv') hw'
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring

lemma small_bound {a N x : ℕ} (ha : 1 ≤ a) (hx : 0 < x) (hy : x + 1 ≤ N) :
    |(x : ℝ) * ((x : ℝ) + 1) *
        (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / (a : ℝ)| ≤
      4 * ((x : ℝ) * ((x : ℝ) + 1)) / ((N : ℝ) + 1) := by
  let A : ℝ := a
  let t : ℝ := x
  let s : ℝ := t * (t + 1)
  let c : ℝ := 4 / ((N : ℝ) + 1)
  let e : ℝ := reciprocalMean a N x - 1 / (A * t)
  let e' : ℝ := reciprocalMean a N (x + 1) - 1 / (A * (t + 1))
  have hA : 0 < A := by
    change 0 < (a : ℝ)
    exact_mod_cast (show 0 < a by omega)
  have ht : 0 < t := by
    change 0 < (x : ℝ)
    exact_mod_cast hx
  have hs : 0 ≤ s := mul_nonneg ht.le (by linarith)
  have he : 0 ≤ e ∧ e ≤ c := mean_bounds a N x ha (by omega) hx
  have he' : 0 ≤ e' ∧ e' ≤ c := by
    simpa only [Nat.cast_add, Nat.cast_one] using mean_bounds a N (x + 1) ha hy (by omega)
  have hi : s * (1 / (A * t) - 1 / (A * (t + 1))) = 1 / A := by
    dsimp only [s]
    field_simp [hA.ne', ht.ne', show t + 1 ≠ 0 by positivity] <;> ring
  have h : s * (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / A =
      s * e - s * e' := by
    dsimp only [e, e']
    linear_combination hi
  change |s * (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / A| ≤
    4 * s / ((N : ℝ) + 1)
  have hc : 4 * s / ((N : ℝ) + 1) = s * c := by
    dsimp only [c]
    simp only [div_eq_mul_inv]
    ring
  rw [h, hc, abs_le]
  have h₁ := mul_nonneg hs he.1
  have h₂ := mul_nonneg hs he'.1
  have h₃ := mul_le_mul_of_nonneg_left he.2 hs
  have h₄ := mul_le_mul_of_nonneg_left he'.2 hs
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 3000000 in
lemma large_bound {a N x : ℕ} (ha : 1 ≤ a) (hx : 0 < x) (hy : x + 1 ≤ N) :
    |(x : ℝ) * ((x : ℝ) + 1) *
        (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / (a : ℝ)| ≤
      7 / (x : ℝ) := by
  let A : ℝ := a
  let n : ℝ := N
  let t : ℝ := x
  let s : ℝ := t * (t + 1)
  let p := factor A n t 1
  let p' := factor A n (t + 1) 1
  let q := factor A n t 2
  let q' := factor A n (t + 1) 2
  let r := reciprocalMean a N x - p - p * q
  let r' := reciprocalMean a N (x + 1) - p' - p' * q'
  let d₁ := s * (p - p')
  let d₂ := s * (q - q')
  have hA : 1 ≤ A := by
    change 1 ≤ (a : ℝ)
    exact_mod_cast ha
  have hA' : 0 < A := by linarith
  have ht : 0 < t := by
    change 0 < (x : ℝ)
    exact_mod_cast hx
  have ht₁ : 1 ≤ t := by
    change 1 ≤ (x : ℝ)
    exact_mod_cast (show 1 ≤ x by omega)
  have ht' : 0 < t + 1 := by linarith
  have htn' : t + 1 ≤ n := by
    have h : ((x + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy
    simpa only [Nat.cast_add, Nat.cast_one, t, n] using h
  have htn : t ≤ n := by linarith
  have hs : 0 ≤ s := mul_nonneg ht.le ht'.le
  have hI : 1 / A ≤ 1 := (div_le_iff₀ hA').2 (by linarith)
  have hp : 0 ≤ p ∧ p ≤ 1 / t := factor_bounds hA ht htn (by norm_num)
  have hq : 0 ≤ q' ∧ q' ≤ 1 / (t + 1) := factor_bounds hA ht' htn' (by norm_num)
  have hq' : q' ≤ 1 / t := hq.2.trans (div_antitone_den (by norm_num) ht (by linarith))
  have hd₁ : 0 ≤ d₁ ∧ d₁ ≤ 1 / A ∧ 1 / A - d₁ ≤ 3 / t := by
    simpa only [mul_one] using factor_difference hA ht htn (show (0 : ℝ) < 1 by norm_num)
  have hd₂ : 0 ≤ d₂ ∧ d₂ ≤ 1 / A ∧ 1 / A - d₂ ≤ 3 * 2 / t :=
    factor_difference hA ht htn (show (0 : ℝ) < 2 by norm_num)
  have hr : 0 ≤ r ∧ r ≤ 2 / (t * t * t) :=
    remainder_bounds a N x ha (by omega) ht (by rfl)
  have hr' : 0 ≤ r' ∧ r' ≤ 2 / (t * t * t) := by
    have h : t ≤ ((x + 1 : ℕ) : ℝ) := by
      change (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ)
      exact_mod_cast (show x ≤ x + 1 by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using remainder_bounds a N (x + 1) ha hy ht h
  have hprod : s * (p * q - p' * q') = p * d₂ + q' * d₁ := by
    dsimp only [d₁, d₂]
    ring
  have hprod₀ : 0 ≤ s * (p * q - p' * q') := by
    rw [hprod]
    exact add_nonneg (mul_nonneg hp.1 hd₂.1) (mul_nonneg hq.1 hd₁.1)
  have hprod₁ : s * (p * q - p' * q') ≤ 2 / t := by
    rw [hprod]
    calc
      _ ≤ (1 / t) * 1 + (1 / t) * 1 := add_le_add
        (mul_le_mul hp.2 (hd₂.2.1.trans hI) hd₂.1 (by positivity))
        (mul_le_mul hq' (hd₁.2.1.trans hI) hd₁.1 (by positivity))
      _ = _ := by
        simp only [div_eq_mul_inv, one_mul, mul_one]
        ring
  have hscale : s * (2 / (t * t * t)) ≤ 4 / t := by
    calc
      _ ≤ (t * (2 * t)) * (2 / (t * t * t)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show t + 1 ≤ 2 * t by linarith) ht.le) (by positivity)
      _ = _ := by field_simp [ht.ne'] <;> ring
  have hr₀ := mul_nonneg hs hr.1
  have hr₁ := (mul_le_mul_of_nonneg_left hr.2 hs).trans hscale
  have hr'₀ := mul_nonneg hs hr'.1
  have hr'₁ := (mul_le_mul_of_nonneg_left hr'.2 hs).trans hscale
  have he : s * (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / A =
      (d₁ - 1 / A) + s * (p * q - p' * q') + (s * r - s * r') := by
    dsimp only [d₁, r, r']
    ring
  change |s * (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / A| ≤ 7 / t
  rw [he, abs_le]
  have hlow := hd₁.2.2
  have hupp := hd₁.2.1
  simp only [div_eq_mul_inv, one_mul] at hlow hupp hprod₁ hr₁ hr'₁ ⊢
  constructor
  · linarith only [hlow, hprod₀, hr₀, hr'₁]
  · linarith only [hupp, hprod₁, hr₁, hr'₀, inv_nonneg.mpr ht.le]

end OMA.Mo195442Proof

open OMA.Mo195442Proof

theorem OMA.solution : type_of% @OMA.S_mo_195442.main := by
  intro a ha ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (7 / ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ((K : ℝ) * ((K : ℝ) + 1)) / ε)
  refine ⟨N₀, ?_⟩
  intro N hN x hx hxy
  have ha' : 1 ≤ a := by omega
  have hy : x + 1 ≤ N := by omega
  by_cases h : K ≤ x
  · have h' : (K : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    refine (large_bound ha' hx hy).trans_lt ((div_lt_iff₀ hx').2 ?_)
    have hh := (div_lt_iff₀ hε).1 (hK.trans_le h')
    simpa only [mul_comm] using hh
  · have h' : x ≤ K := by omega
    have hxK : (x : ℝ) ≤ (K : ℝ) := by exact_mod_cast h'
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN'' : (N₀ : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hh := (div_lt_iff₀ hε).1 (hN₀.trans_le hN'')
    have hprod : (x : ℝ) * ((x : ℝ) + 1) ≤ (K : ℝ) * ((K : ℝ) + 1) :=
      mul_le_mul hxK (by linarith only [hxK]) (by positivity) (by positivity)
    refine (small_bound ha' hx hy).trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
    exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_lt
      (by simpa only [mul_comm ((N : ℝ) + 1) ε] using hh)
