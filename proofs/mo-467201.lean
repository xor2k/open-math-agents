import OMAStatements.S_mo_467201
import Mathlib

noncomputable section

private def fourierWeight (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))

private def intervalCoeff (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), fourierWeight k t * u t

private lemma continuous_fourierWeight (k : ℤ) : Continuous (fourierWeight k) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourierWeight_add (k : ℤ) (s t : ℝ) :
    fourierWeight k (s + t) = fourierWeight k s * fourierWeight k t := by
  simp only [fourierWeight, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma fourierWeight_neg (k : ℤ) (t : ℝ) :
    fourierWeight k (-t) = fourierWeight (-k) t := by
  simp only [fourierWeight, Int.cast_neg, Complex.ofReal_neg, mul_neg, neg_mul]

private lemma periodic_fourierWeight (k : ℤ) :
    Function.Periodic (fourierWeight k) (2 * Real.pi) := by
  have h : fourierWeight k (2 * Real.pi) = 1 := by
    unfold fourierWeight
    rw [show -Complex.I * (k : ℂ) * (↑((2 * Real.pi) : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  intro t
  exact (fourierWeight_add k t (2 * Real.pi)).trans (by rw [h, mul_one])

private lemma intervalCoeff_zero (u : ℝ → ℂ) :
    intervalCoeff u 0 = ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by
  simp [intervalCoeff, fourierWeight]

private lemma eq_zero_of_all_intervalCoeff_zero (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi)) (hcoeff : ∀ k : ℤ, intervalCoeff u k = 0) :
    ∀ t : ℝ, u t = 0 := by
  let : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩
  let U : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, hu.quotient_lift _⟩
  have hfourier (k : ℤ) : fourierCoeff U k = 0 := by
    rw [fourierCoeff_eq_intervalIntegral U k 0, zero_add]
    have h_eq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) • U x) = intervalCoeff u k := by
      unfold intervalCoeff
      congr 1
      ext t
      simp only [U, smul_eq_mul, fourier_coe_apply, fourierWeight]
      congr 2
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    rw [h_eq, hcoeff k, smul_zero]
  have hzero : (fourierCoeff U : ℤ → ℂ) = 0 := funext hfourier
  have hs : Summable (fourierCoeff U) := hzero ▸ summable_zero
  intro t
  have hsum := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (2 * Real.pi))
  simp only [hfourier, zero_smul] at hsum
  exact hsum.unique hasSum_zero

private lemma intervalCoeff_reflect (u : ℝ → ℂ) (hper : Function.Periodic u (2 * Real.pi))
    (k : ℤ) : intervalCoeff (fun t => u (-t)) k = intervalCoeff u (-k) := by
  let F : ℝ → ℂ := fun t => fourierWeight (-k) t * u t
  have hF : Function.Periodic F (2 * Real.pi) := (periodic_fourierWeight (-k)).mul hper
  have h₁ : intervalCoeff (fun t => u (-t)) k = ∫ t in (0 : ℝ)..(2 * Real.pi), F (-t) := by
    simp [intervalCoeff, F, fourierWeight_neg]
  have h₂ : (∫ t in (0 : ℝ)..(2 * Real.pi), F (-t)) = ∫ t in -(2 * Real.pi)..(0 : ℝ), F t := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := (2 * Real.pi)) (f := F))
  have h₃ : (∫ t in -(2 * Real.pi)..(0 : ℝ), F t) = intervalCoeff u (-k) := by
    change (∫ t in -(2 * Real.pi)..(0 : ℝ), F t) = ∫ t in (0 : ℝ)..(2 * Real.pi), F t
    simpa only [neg_add_cancel, zero_add] using hF.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  exact h₁.trans (h₂.trans h₃)

private lemma exists_pos_intervalCoeff_ne_zero (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi)) (hne : ∃ t, u t ≠ 0) (hmean : intervalCoeff u 0 = 0)
    (hsym : (∀ t, u (-t) = u t) ∨ (∀ t, u (-t) = -u t)) :
    ∃ k : ℕ, 0 < k ∧ intervalCoeff u k ≠ 0 := by
  have hreflect (k : ℤ) : intervalCoeff u (-k) = 0 → intervalCoeff u k = 0 := by
    intro hk
    have h := (intervalCoeff_reflect u hper k).trans hk
    rcases hsym with heven | hodd
    · simpa only [heven] using h
    · simp only [intervalCoeff, hodd, mul_neg, intervalIntegral.integral_neg] at h
      exact neg_eq_zero.mp h
  by_contra h
  push Not at h
  have hpositive (k : ℤ) (hk : 0 < k) : intervalCoeff u k = 0 := by
    have hcast : (k.toNat : ℤ) = k := by omega
    simpa only [hcast] using h k.toNat (by omega)
  have hall (k : ℤ) : intervalCoeff u k = 0 := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · exact hreflect k (hpositive (-k) (by omega))
    · exact hmean
    · exact hpositive k hk
  obtain ⟨t, ht⟩ := hne
  exact ht (eq_zero_of_all_intervalCoeff_zero u hu hper hall t)

private lemma intervalCoeff_dilate_mul (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi)) (n k : ℤ) (hn : n ≠ 0) :
    intervalCoeff (fun t => u ((n : ℝ) * t)) (n * k) = intervalCoeff u k := by
  let F : ℝ → ℂ := fun t => fourierWeight k t * u t
  have hF : Function.Periodic F (2 * Real.pi) := (periodic_fourierWeight k).mul hper
  have hcont : Continuous F := (continuous_fourierWeight k).mul hu
  have hweight (t : ℝ) : fourierWeight (n * k) t = fourierWeight k ((n : ℝ) * t) := by
    unfold fourierWeight
    congr 1
    push_cast
    ring
  have hperiods : (∫ t in (0 : ℝ)..(n • (2 * Real.pi)), F t) = n • ∫ t in (0 : ℝ)..(2 * Real.pi), F t := by
    simpa only [zero_add] using
      hF.intervalIntegral_add_zsmul_eq n 0 (fun a b => hcont.intervalIntegrable a b)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold intervalCoeff
  simp_rw [hweight]
  change (∫ t in (0 : ℝ)..(2 * Real.pi), F ((n : ℝ) * t)) = ∫ t in (0 : ℝ)..(2 * Real.pi), F t
  rw [intervalIntegral.integral_comp_mul_left F hnR, mul_zero, ← zsmul_eq_mul, hperiods,
    ← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]

private lemma fourierWeight_div_period_ne_one (n k : ℤ) (hn : n ≠ 0) (hndvd : ¬ n ∣ k) :
    fourierWeight k ((2 * Real.pi) / (n : ℝ)) ≠ 1 := by
  intro h
  obtain ⟨d, hd⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscale : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have heq : (-(k : ℂ) / n) * (2 * (Real.pi : ℂ) * Complex.I) =
      (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [← hd]
    push_cast
    ring
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hprod := (div_eq_iff hnC).mp (mul_right_cancel₀ hscale heq)
  refine hndvd ⟨-d, ?_⟩
  have hcast : (k : ℂ) = (n : ℂ) * (-(d : ℂ)) := by linear_combination -hprod
  exact_mod_cast hcast

private lemma intervalCoeff_dilate_of_not_dvd (u : ℝ → ℂ) (hper : Function.Periodic u (2 * Real.pi))
    (n k : ℤ) (hn : n ≠ 0) (hndvd : ¬ n ∣ k) :
    intervalCoeff (fun t => u ((n : ℝ) * t)) k = 0 := by
  let a : ℝ := (2 * Real.pi) / (n : ℝ)
  let F : ℝ → ℂ := fun t => fourierWeight k t * u ((n : ℝ) * t)
  have hp : Function.Periodic (fun t : ℝ => u ((n : ℝ) * t)) (2 * Real.pi) := by
    intro t
    change u ((n : ℝ) * (t + (2 * Real.pi))) = u ((n : ℝ) * t)
    rw [mul_add]
    exact (hper.int_mul n) _
  have hF : Function.Periodic F (2 * Real.pi) := (periodic_fourierWeight k).mul hp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hshift (t : ℝ) : F (t + a) = fourierWeight k a * F t := by
    have ha : (n : ℝ) * a = (2 * Real.pi) := by dsimp [a]; field_simp
    unfold F
    rw [fourierWeight_add, mul_add, ha, hper, mul_assoc, mul_left_comm]
  have htranslate : (∫ t in (0 : ℝ)..(2 * Real.pi), F (t + a)) = ∫ t in (0 : ℝ)..(2 * Real.pi), F t := by
    calc
      _ = ∫ t in a..a + (2 * Real.pi), F t := by
        simpa only [zero_add, add_comm (2 * Real.pi) a] using
          intervalIntegral.integral_comp_add_right (a := 0) (b := (2 * Real.pi)) F a
      _ = _ := by simpa only [zero_add] using hF.intervalIntegral_add_eq a 0
  simp_rw [hshift, intervalIntegral.integral_const_mul] at htranslate
  have hzero : (fourierWeight k a - 1) * (∫ t in (0 : ℝ)..(2 * Real.pi), F t) = 0 := by
    rw [sub_mul, one_mul, htranslate, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr (fourierWeight_div_period_ne_one n k hn hndvd))

private lemma intervalCoeff_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ → ℂ)
    (hu : ∀ i ∈ s, Continuous (u i)) (k : ℤ) :
    intervalCoeff (fun t => ∑ i ∈ s, c i * u i t) k =
      ∑ i ∈ s, c i * intervalCoeff (u i) k := by
  simp_rw [intervalCoeff, Finset.mul_sum, mul_left_comm (fourierWeight k _)]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i hi
    exact (continuous_const.mul ((continuous_fourierWeight k).mul (hu i hi))).intervalIntegrable _ _

private lemma sum_intervalCoeff_eq_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (u : ι → ℝ → ℂ) (hu : ∀ i ∈ s, Continuous (u i))
    (h : ∀ t, ∑ i ∈ s, c i * u i t = 0) (k : ℤ) :
    ∑ i ∈ s, c i * intervalCoeff (u i) k = 0 := by
  calc
    _ = intervalCoeff (fun t => ∑ i ∈ s, c i * u i t) k :=
      (intervalCoeff_sum s c u hu k).symm
    _ = 0 := by
      rw [show (fun t => ∑ i ∈ s, c i * u i t) = (fun _ => 0) from funext h]
      simp [intervalCoeff]

/-- In a nonzero relation among positive dilations, the least active dilation and the
least positive Fourier mode give a nonzero coefficient at the product of their indices.
This is the argument of an_ordinary_mathematician on MathOverflow (answer 467329). -/
private lemma coeffs_zero_of_pos_dilate_sum (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi)) (hfreq : ∃ k : ℕ, 0 < k ∧ intervalCoeff u k ≠ 0)
    (s : Finset ℤ) (c : ℤ → ℂ) (hpos : ∀ i ∈ s, 0 < i)
    (hsum : ∀ t, ∑ i ∈ s, c i * u ((i : ℝ) * t) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  intro i hi
  by_contra hci
  let support := s.filter (fun n => c n ≠ 0)
  have hnonempty : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let n₀ := support.min' hnonempty
  have hn₀ : n₀ ∈ s ∧ c n₀ ≠ 0 := Finset.mem_filter.mp (Finset.min'_mem _ _)
  have hn₀pos : 0 < n₀ := hpos n₀ hn₀.1
  let d := Nat.find hfreq
  have hd : 0 < d ∧ intervalCoeff u d ≠ 0 := Nat.find_spec hfreq
  have hzero := sum_intervalCoeff_eq_zero s c (fun n t => u ((n : ℝ) * t))
    (fun _ _ => hu.comp (continuous_const.mul continuous_id)) hsum ((d : ℤ) * n₀)
  have hsingle : (∑ n ∈ s, c n * intervalCoeff (fun t => u ((n : ℝ) * t)) ((d : ℤ) * n₀)) =
      c n₀ * intervalCoeff u d := by
    rw [Finset.sum_eq_single_of_mem n₀ hn₀.1]
    · rw [mul_comm (d : ℤ), intervalCoeff_dilate_mul u hu hper n₀ d hn₀pos.ne']
    · intro n hn hne
      by_cases hc : c n = 0
      · simp only [hc, zero_mul]
      have hlt : n₀ < n :=
        lt_of_le_of_ne (Finset.min'_le support n (Finset.mem_filter.mpr ⟨hn, hc⟩)) hne.symm
      have hnpos : 0 < n := hpos n hn
      by_cases hdvd : n ∣ (d : ℤ) * n₀
      · obtain ⟨j, hj⟩ := hdvd
        have hkpos : 0 < (d : ℤ) * n₀ := mul_pos (by exact_mod_cast hd.1) hn₀pos
        have hjpos : 0 < j := pos_of_mul_pos_right (hj ▸ hkpos) hnpos.le
        have hjlt : j < (d : ℤ) := by
          apply lt_of_mul_lt_mul_left _ hn₀pos.le
          calc
            n₀ * j < n * j := mul_lt_mul_of_pos_right hlt hjpos
            _ = n₀ * (d : ℤ) := hj.symm.trans (mul_comm _ _)
        have hjzero : intervalCoeff u j = 0 := by
          by_contra hjne
          have hcast : (j.toNat : ℤ) = j := by omega
          have hjfreq : 0 < j.toNat ∧ intervalCoeff u j.toNat ≠ 0 :=
            ⟨by omega, by simpa only [hcast] using hjne⟩
          exact Nat.find_min hfreq (show j.toNat < d by omega) hjfreq
        rw [hj, intervalCoeff_dilate_mul u hu hper n j hnpos.ne', hjzero, mul_zero]
      · rw [intervalCoeff_dilate_of_not_dvd u hper n _ hnpos.ne' hdvd, mul_zero]
  exact (mul_ne_zero hn₀.2 hd.2) (hsingle.symm.trans hzero)

private lemma sum_dilations_pair (s : Finset ℤ) (hpos : ∀ i ∈ s, 0 < i)
    (c : ℤ → ℂ) (u : ℝ → ℂ) (ε : ℂ)
    (hreflect : ∀ t, u (-t) = ε * u t) (hzero : c 0 = 0) (t : ℝ) :
    (∑ i ∈ insert 0 (s ∪ s.image Neg.neg), c i * u ((i : ℝ) * t)) =
      ∑ i ∈ s, (c i + ε * c (-i)) * u ((i : ℝ) * t) := by
  have hneg (i : ℤ) (hi : i ∈ s.image Neg.neg) : i < 0 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact neg_neg_of_pos (hpos j hj)
  have hdis : Disjoint s (s.image Neg.neg) := Finset.disjoint_left.mpr
    (fun {i} hip hin => (not_lt_of_ge (hpos i hip).le) (hneg i hin))
  have hz : (0 : ℤ) ∉ s ∪ s.image Neg.neg := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact lt_irrefl _ (hpos 0 hz)
    · exact lt_irrefl _ (hneg 0 hz)
  rw [Finset.sum_insert hz, hzero, zero_mul, zero_add, Finset.sum_union hdis,
    Finset.sum_image (fun _ _ _ _ h => neg_injective h), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change c i * u ((i : ℝ) * t) + c (-i) * u (((-i : ℤ) : ℝ) * t) = _
  rw [Int.cast_neg, neg_mul, hreflect]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  intro f hcontinuous hperiod hnonvanishing hinjective hmean
  rw [linearIndependent_iff'']
  intro s c hsupport hrelation
  have hsum (t : ℝ) : ∑ i ∈ s, c i * f ((i : ℝ) * t) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hrelation t

  -- The zero Fourier mode singles out the constant dilation.
  have hc₀ : c 0 = 0 := by
    by_cases hmem : (0 : ℤ) ∈ s
    · have hzero := sum_intervalCoeff_eq_zero s c (fun n t => f ((n : ℝ) * t))
        (fun _ _ => hcontinuous.comp (continuous_const.mul continuous_id)) hsum 0
      have hterm (n : ℤ) (hn : n ≠ 0) :
          c n * intervalCoeff (fun t => f ((n : ℝ) * t)) 0 = 0 := by
        have hdilate := intervalCoeff_dilate_mul f hcontinuous hperiod n 0 hn
        rw [mul_zero, intervalCoeff_zero f, hmean] at hdilate
        rw [hdilate, mul_zero]
      rw [Finset.sum_eq_single_of_mem 0 hmem (fun n _ hn => hterm n hn),
        intervalCoeff_zero] at hzero
      simp only [Int.cast_zero, zero_mul, intervalIntegral.integral_const, sub_zero] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right
        (smul_ne_zero (show (2 * Real.pi) ≠ 0 by positivity) (hnonvanishing 0))
    · exact hsupport 0 hmem

  let g : ℝ → ℂ := fun t => f t + f (-t)
  let h : ℝ → ℂ := fun t => f t - f (-t)
  have hfcont_neg : Continuous (fun t : ℝ => f (-t)) := hcontinuous.comp continuous_neg
  have hfper_neg : Function.Periodic (fun t : ℝ => f (-t)) (2 * Real.pi) := by
    intro t
    change f (-(t + (2 * Real.pi))) = f (-t)
    rw [neg_add, ← sub_eq_add_neg, hperiod.sub_eq]
  have hfmean_neg : (∫ t in (0 : ℝ)..(2 * Real.pi), f (-t)) = 0 := by
    simpa [intervalCoeff_zero, hmean] using intervalCoeff_reflect f hperiod 0
  have hfint := hcontinuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hfint_neg := hfcont_neg.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hg_cont : Continuous g := hcontinuous.add hfcont_neg
  have hh_cont : Continuous h := hcontinuous.sub hfcont_neg
  have hg_per : Function.Periodic g (2 * Real.pi) := hperiod.add hfper_neg
  have hh_per : Function.Periodic h (2 * Real.pi) := hperiod.sub hfper_neg
  have hg_even (t : ℝ) : g (-t) = g t := by simp [g, add_comm]
  have hh_odd (t : ℝ) : h (-t) = -h t := by simp [h, neg_sub]
  have hg_mean : intervalCoeff g 0 = 0 := by
    rw [intervalCoeff_zero]
    unfold g
    rw [intervalIntegral.integral_add hfint hfint_neg, hmean, hfmean_neg, add_zero]
  have hh_mean : intervalCoeff h 0 = 0 := by
    rw [intervalCoeff_zero]
    unfold h
    rw [intervalIntegral.integral_sub hfint hfint_neg, hmean, hfmean_neg, sub_zero]
  have hg_ne : ∃ t, g t ≠ 0 := by
    use 0
    change f 0 + f (-0) ≠ 0
    rw [neg_zero, ← two_mul]
    exact mul_ne_zero (by norm_num) (hnonvanishing 0)
  have hh_ne : ∃ t, h t ≠ 0 := by
    refine ⟨Real.pi / 2, sub_ne_zero.mpr ?_⟩
    rw [← hperiod.sub_eq' (x := Real.pi / 2)]
    intro heq
    have ha : Real.pi / 2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hb : (2 * Real.pi) - Real.pi / 2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have := hinjective ha hb heq
    linarith [Real.pi_pos]
  have hg_freq := exists_pos_intervalCoeff_ne_zero g hg_cont hg_per hg_ne hg_mean (Or.inl hg_even)
  have hh_freq := exists_pos_intervalCoeff_ne_zero h hh_cont hh_per hh_ne hh_mean (Or.inr hh_odd)

  have hsum_neg (t : ℝ) : ∑ i ∈ s, c i * f (-((i : ℝ) * t)) = 0 := by
    simpa only [mul_neg] using hsum (-t)
  have hsum_g (t : ℝ) : ∑ i ∈ s, c i * g ((i : ℝ) * t) = 0 := by
    simp only [g, mul_add, Finset.sum_add_distrib, hsum, hsum_neg, add_zero]
  have hsum_h (t : ℝ) : ∑ i ∈ s, c i * h ((i : ℝ) * t) = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, hsum, hsum_neg, sub_zero]

  let positive := (s ∪ s.image Neg.neg).filter (fun i => 0 < i)
  have hpos (i : ℤ) (hi : i ∈ positive) : 0 < i := (Finset.mem_filter.mp hi).2
  have hpos_mem {i : ℤ} (hi : i ∈ s) (hpi : 0 < i) : i ∈ positive :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi, hpi⟩
  have hneg_mem {i : ℤ} (hi : i ∈ s) (hni : i < 0) : -i ∈ positive :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hi),
      neg_pos.mpr hni⟩
  have hsubset : s ⊆ insert 0 (positive ∪ positive.image Neg.neg) := by
    intro i hi
    rcases lt_trichotomy i 0 with hni | rfl | hpi
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      exact ⟨-i, hneg_mem hi hni, neg_neg i⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpos_mem hi hpi))
  have hpaired (u : ℝ → ℂ) (ε : ℂ) (hu : ∀ t, u (-t) = ε * u t)
      (hsum_u : ∀ t, ∑ i ∈ s, c i * u ((i : ℝ) * t) = 0) (t : ℝ) :
      ∑ i ∈ positive, (c i + ε * c (-i)) * u ((i : ℝ) * t) = 0 := by
    rw [← sum_dilations_pair positive hpos c u ε hu hc₀ t, ← Finset.sum_subset hsubset]
    · exact hsum_u t
    · intro i _ hi
      rw [hsupport i hi, zero_mul]
  have hcoeff_even := coeffs_zero_of_pos_dilate_sum g hg_cont hg_per hg_freq positive
    (fun i => c i + 1 * c (-i)) hpos
    (hpaired g 1 (by simpa only [one_mul] using hg_even) hsum_g)
  have hcoeff_odd := coeffs_zero_of_pos_dilate_sum h hh_cont hh_per hh_freq positive
    (fun i => c i + (-1) * c (-i)) hpos
    (hpaired h (-1) (by simpa only [neg_mul, one_mul] using hh_odd) hsum_h)
  have hboth (i : ℤ) (hi : i ∈ positive) : c i = 0 ∧ c (-i) = 0 := by
    have he := hcoeff_even i hi
    have ho := hcoeff_odd i hi
    simp only [one_mul] at he
    simp only [neg_mul, one_mul] at ho
    have hci : c i = 0 := by linear_combination (1 / 2 : ℂ) * he + (1 / 2 : ℂ) * ho
    exact ⟨hci, by simpa only [hci, zero_add] using he⟩
  intro i
  by_cases hi : i ∈ s
  · rcases lt_trichotomy i 0 with hni | rfl | hpi
    · simpa only [neg_neg] using (hboth (-i) (hneg_mem hi hni)).2
    · exact hc₀
    · exact (hboth i (hpos_mem hi hpi)).1
  · exact hsupport i hi
