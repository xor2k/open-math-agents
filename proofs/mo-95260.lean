import OMAStatements.S_mo_95260
open OMA.S_mo_95260
open Set MeasureTheory Filter

namespace Mo95260Proof

lemma clip_mem (x : ℝ) : max (-1) (min x 0) ∈ Icc (-1 : ℝ) 0 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma primitive_deriv (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..z, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma integrand_continuous {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun t : ℝ => g (t - 1) ^ a) :=
  (hg.comp (continuous_id.sub continuous_const)).rpow_const (fun _ => Or.inr ha)

lemma qcontinuous (A a : ℝ) (h : ℝ → ℝ) (ha : 0 ≤ a)
    (hh : ContinuousOn h (Icc (-1) 0)) (n : ℕ) :
    Continuous (quadrature A a h n) := by
  have hc : Continuous (fun x : ℝ => h (max (-1) (min x 0))) :=
    hh.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clip_mem
  induction n with
  | zero => exact hc
  | succ n ih =>
      let f : ℝ → ℝ := fun t => quadrature A a h n (t - 1) ^ a
      have hf : Continuous f := integrand_continuous ih ha
      have hp : Continuous (fun z : ℝ => ∫ t in (0 : ℝ)..z, f t) :=
        continuous_iff_continuousAt.mpr (fun x => (primitive_deriv f hf x).continuousAt)
      exact hc.add (continuous_const.mul (hp.comp (continuous_id.max continuous_const)))

lemma qpositive (A a : ℝ) (h : ℝ → ℝ) (hA : 0 < A)
    (hh : ∀ x ∈ Icc (-1 : ℝ) 0, 0 < h x) (n : ℕ) (x : ℝ) :
    0 < quadrature A a h n x := by
  induction n generalizing x with
  | zero => exact hh _ (clip_mem x)
  | succ n ih =>
      have hi : 0 ≤ ∫ t in (0 : ℝ)..max x 0, quadrature A a h n (t - 1) ^ a :=
        intervalIntegral.integral_nonneg (le_max_right _ _)
          (fun t _ => Real.rpow_nonneg (ih (t - 1)).le _)
      exact add_pos_of_pos_of_nonneg (hh _ (clip_mem x)) (mul_nonneg hA.le hi)

lemma stable (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    ∀ x ≤ (n : ℝ), quadrature A a h (n + 1) x = quadrature A a h n x := by
  induction n with
  | zero =>
      intro x hx
      rw [Nat.cast_zero] at hx
      simp [quadrature, max_eq_right hx]
  | succ n ih =>
      intro x hx
      rw [Nat.cast_succ] at hx
      have hmax : max x 0 ≤ (n : ℝ) + 1 := max_le hx (by positivity)
      have hi :
          (∫ t in (0 : ℝ)..max x 0, quadrature A a h (n + 1) (t - 1) ^ a) =
          ∫ t in (0 : ℝ)..max x 0, quadrature A a h n (t - 1) ^ a := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_max_right x 0)] at ht
        have ht' : t - 1 ≤ (n : ℝ) := by linarith [ht.2]
        change quadrature A a h (n + 1) (t - 1) ^ a = quadrature A a h n (t - 1) ^ a
        rw [ih _ ht']
      change h (max (-1) (min x 0)) + A *
          (∫ t in (0 : ℝ)..max x 0, quadrature A a h (n + 1) (t - 1) ^ a) =
        h (max (-1) (min x 0)) + A *
          (∫ t in (0 : ℝ)..max x 0, quadrature A a h n (t - 1) ^ a)
      rw [hi]

lemma stable_le (A a : ℝ) (h : ℝ → ℝ) (n m : ℕ) (hnm : n ≤ m)
    (x : ℝ) (hx : x ≤ (n : ℝ)) :
    quadrature A a h m x = quadrature A a h n x := by
  induction m with
  | zero =>
      have he : n = 0 := by omega
      subst n
      rfl
  | succ m ih =>
      by_cases he : n = m + 1
      · subst n
        rfl
      · have hm : n ≤ m := by omega
        have hm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact (stable A a h m x (hx.trans hm')).trans (ih hm)

end Mo95260Proof

open Mo95260Proof

theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  classical
  intro A a h hA ha _ hh hhpos
  have hex (x : ℝ) : ∃ n : ℕ, x ≤ (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.le⟩
  let y (x : ℝ) : ℝ := quadrature A a h (Classical.choose (hex x)) x
  have hy (n : ℕ) (x : ℝ) (hx : x ≤ (n : ℝ)) : y x = quadrature A a h n x := by
    let m := Classical.choose (hex x)
    have hm : x ≤ (m : ℝ) := Classical.choose_spec (hex x)
    change quadrature A a h m x = quadrature A a h n x
    rcases le_total n m with hnm | hmn
    · exact stable_le A a h n m hnm x hx
    · exact (stable_le A a h m n hmn x hm).symm
  refine ⟨y, ?_, ?_, ?_, ?_, hy⟩
  · intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hc : ContinuousOn y (Iio (n : ℝ)) :=
      (qcontinuous A a h ha.le hh n).continuousOn.congr
        (fun z hz => hy n z (le_of_lt hz))
    exact (hc.continuousAt (Iio_mem_nhds hn)).continuousWithinAt
  · intro x hx
    rw [hy 0 x (by simpa using hx.2)]
    change h (max (-1) (min x 0)) = h x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  · intro x _
    exact qpositive A a h hA hhpos (Classical.choose (hex x)) x
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    let f : ℝ → ℝ := fun t => quadrature A a h n (t - 1) ^ a
    have hf : Continuous f := integrand_continuous (qcontinuous A a h ha.le hh n) ha.le
    have hd : HasDerivAt (fun z : ℝ => h 0 + A * (∫ t in (0 : ℝ)..z, f t)) (A * f x) x :=
      ((primitive_deriv f hf x).const_mul A).const_add (h 0)
    have hxn : x < ((n + 1 : ℕ) : ℝ) := by rw [Nat.cast_succ]; linarith
    have he : y =ᶠ[nhds x] (fun z : ℝ => h 0 + A * (∫ t in (0 : ℝ)..z, f t)) := by
      filter_upwards [Ioi_mem_nhds hx, Iio_mem_nhds hxn] with z hz hz'
      have hz0 : 0 ≤ z := le_of_lt hz
      rw [hy (n + 1) z (le_of_lt hz')]
      change h (max (-1) (min z 0)) + A * (∫ t in (0 : ℝ)..max z 0, f t) =
        h 0 + A * (∫ t in (0 : ℝ)..z, f t)
      rw [max_eq_left hz0, min_eq_right hz0, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    have hdelay : x - 1 ≤ (n : ℝ) := by linarith
    simpa only [f, ← hy n (x - 1) hdelay] using hd.congr_of_eventuallyEq he
