import OMAStatements.S_mo_283077
import Mathlib

namespace P283077
open OMA.S_mo_283077 Filter

lemma integral_of_deriv {A A' : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (A' x) x) (hc : Continuous A')
    (x0 x : ℝ) : A x = A x0 + ∫ s in x0..x, A' s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hA y)
    (hc.intervalIntegrable _ _)]
  ring

/-- variation of constants, with an arbitrary base point. -/
lemma vc (V : ℝ → ℝ) (E : ℝ) (p p' q q' u u' g : ℝ → ℝ)
    (hp : ∀ x, SolvesAt V E p p' x) (hq : ∀ x, SolvesAt V E q q' x)
    (hW : ∀ x, p x * q' x - p' x * q x = 1)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' ((V x - E) * u x + g x) x)
    (hg : Continuous g) (x0 : ℝ) (h0 : u x0 = 0) (h0' : u' x0 = 0) (x : ℝ) :
    u x = q x * (∫ s in x0..x, g s * p s) - p x * ∫ s in x0..x, g s * q s := by
  have pc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).1.continuousAt
  have qc : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).1.continuousAt
  have hA : ∀ x, HasDerivAt (fun x => u' x * p x - u x * p' x) (g x * p x) x := by
    intro x
    have := (((hu' x).mul (hp x).1).sub ((hu x).mul (hp x).2))
    exact this.congr_deriv (by ring)
  have hB : ∀ x, HasDerivAt (fun x => u' x * q x - u x * q' x) (g x * q x) x := by
    intro x
    have := (((hu' x).mul (hq x).1).sub ((hu x).mul (hq x).2))
    exact this.congr_deriv (by ring)
  have eA := integral_of_deriv hA (hg.mul pc) x0 x
  have eB := integral_of_deriv hB (hg.mul qc) x0 x
  simp only [h0, h0', zero_mul, sub_zero, zero_add] at eA eB
  rw [← eA, ← eB]
  have := hW x
  linear_combination (-(u x)) * this

lemma wronskian (V : ℝ → ℝ) (E : ℝ) (p p' q q' : ℝ → ℝ)
    (hp : ∀ x, SolvesAt V E p p' x) (hq : ∀ x, SolvesAt V E q q' x)
    (h0 : p 0 * q' 0 - p' 0 * q 0 = 1) (x : ℝ) : p x * q' x - p' x * q x = 1 := by
  have hA : ∀ x, HasDerivAt (fun x => p x * q' x - p' x * q x) 0 x := by
    intro x
    have := (((hp x).1.mul (hq x).2).sub ((hp x).2.mul (hq x).1))
    exact this.congr_deriv (by ring)
  have := integral_of_deriv hA continuous_const 0 x
  simp only [intervalIntegral.integral_zero, add_zero] at this
  rw [this, h0]

lemma bound_on (f : ℝ → ℝ) (hf : Continuous f) : ∃ C, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => le_trans (hC s hs) (le_max_left _ _)⟩

lemma int_bound (f : ℝ → ℝ) (C : ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, |f s| ≤ C) : |∫ s in (0:ℝ)..x, f s| ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := C) (f := f)
    (fun s hs => by
      rw [Set.uIoc_of_le hx.1] at hs
      exact hf s ⟨hs.1.le, le_trans hs.2 hx.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf 0 ⟨le_rfl, zero_le_one⟩)
  nlinarith [hx.2]

lemma cont_close (u U0 p q : ℝ → ℝ) (hu : Continuous u) (h : ℝ) (Cp Cq CU : ℝ)
    (hCp : ∀ s ∈ Set.Icc (0:ℝ) 1, |p s| ≤ Cp) (hCq : ∀ s ∈ Set.Icc (0:ℝ) 1, |q s| ≤ Cq)
    (hCU : ∀ s ∈ Set.Icc (0:ℝ) 1, |U0 s| ≤ CU) (hCp0 : 0 ≤ Cp) (hCq0 : 0 ≤ Cq) (hCU0 : 0 ≤ CU)
    (hform : ∀ x, u x = q x * (∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * p s) -
      p x * ∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * q s)
    (hh : 4 * Cp * Cq * |h| ≤ 1) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, |u x| ≤ 4 * Cp * Cq * CU * |h| := by
  obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) (continuous_abs.comp hu).continuousOn
  set M := |u s0|
  have hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |u x| ≤ M := fun x hx => hmax hx
  have hM0 : 0 ≤ M := abs_nonneg _
  have key : ∀ x ∈ Set.Icc (0:ℝ) 1, |u x| ≤ 2 * Cp * Cq * |h| * (M + CU) := by
    intro x hx
    rw [hform x]
    have hb : ∀ r : ℝ → ℝ, ∀ Cr, (∀ s ∈ Set.Icc (0:ℝ) 1, |r s| ≤ Cr) →
        |∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * r s| ≤ |h| * (M + CU) * Cr := by
      intro r Cr hr
      refine int_bound _ _ x hx fun s hs => ?_
      rw [abs_mul, abs_mul, abs_neg]
      have h1 : |U0 s + u s| ≤ M + CU := by
        have := abs_add_le (U0 s) (u s); linarith [hCU s hs, hM s hs]
      have := hr s hs
      have hr0 : 0 ≤ |r s| := abs_nonneg _
      calc |h| * |U0 s + u s| * |r s| ≤ |h| * (M + CU) * |r s| := by gcongr
        _ ≤ |h| * (M + CU) * Cr := by gcongr
    have e1 := hb p Cp hCp
    have e2 := hb q Cq hCq
    have hqx := hCq x hx
    have hpx := hCp x hx
    calc _ ≤ |q x * (∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * p s)| +
          |p x * ∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * q s| := abs_sub _ _
      _ = |q x| * |∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * p s| +
          |p x| * |∫ s in (0:ℝ)..x, (-h * (U0 s + u s)) * q s| := by rw [abs_mul, abs_mul]
      _ ≤ Cq * (|h| * (M + CU) * Cp) + Cp * (|h| * (M + CU) * Cq) := by
          gcongr
      _ = _ := by ring
  have k0 := key s0 hs0
  have hMb : M ≤ 4 * Cp * Cq * CU * |h| := by
    have hh0 : 0 ≤ |h| := abs_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hCp0 hCq0) hh0, mul_nonneg (mul_nonneg (mul_nonneg hCp0 hCq0) hh0) hCU0]
  exact fun x hx => le_trans (hM x hx) hMb

lemma has_deriv (V : ℝ → ℝ) (y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ)
    (h1 : ∀ E x, SolvesAt V E (y₁ E) (z₁ E) x) (h2 : ∀ E x, SolvesAt V E (y₂ E) (z₂ E) x)
    (hi : ∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1) (α E : ℝ) :
    HasDerivAt (fun e => y₁ e 1 + α * y₂ e 1)
      (-(y₂ E 1 * (∫ s in (0:ℝ)..1, (y₁ E s + α * y₂ E s) * y₁ E s) -
        y₁ E 1 * ∫ s in (0:ℝ)..1, (y₁ E s + α * y₂ E s) * y₂ E s)) E := by
  set U : ℝ → ℝ → ℝ := fun e x => y₁ e x + α * y₂ e x with hUdef
  set U' : ℝ → ℝ → ℝ := fun e x => z₁ e x + α * z₂ e x with hU'def
  have hU : ∀ e x, SolvesAt V e (U e) (U' e) x := fun e x =>
    ⟨((h1 e x).1.add ((h2 e x).1.const_mul α)),
      (((h1 e x).2.add ((h2 e x).2.const_mul α)).congr_deriv (by simp only [U]; ring))⟩
  have hW : ∀ x, (y₁ E) x * z₂ E x - z₁ E x * (y₂ E) x = 1 :=
    wronskian V E (y₁ E) (z₁ E) (y₂ E) (z₂ E) (h1 E) (h2 E) (by
      obtain ⟨a, b, c, d⟩ := hi E; rw [a, b, c, d]; ring)
  have Ucont : ∀ e, Continuous (U e) := fun e =>
    continuous_iff_continuousAt.mpr fun x => (hU e x).1.continuousAt
  have pc : Continuous (y₁ E) := continuous_iff_continuousAt.mpr fun x => (h1 E x).1.continuousAt
  have qc : Continuous (y₂ E) := continuous_iff_continuousAt.mpr fun x => (h2 E x).1.continuousAt
  have hdiff : ∀ h x, U (E + h) x - U E x =
      (y₂ E) x * (∫ s in (0:ℝ)..x, (-h * U (E + h) s) * (y₁ E) s) -
        (y₁ E) x * ∫ s in (0:ℝ)..x, (-h * U (E + h) s) * (y₂ E) s := by
    intro h x
    refine vc V E (y₁ E) (z₁ E) (y₂ E) (z₂ E) (fun x => U (E + h) x - U E x)
      (fun x => U' (E + h) x - U' E x) (fun s => -h * U (E + h) s) (h1 E) (h2 E) hW
      (fun x => (hU (E + h) x).1.sub (hU E x).1)
      (fun x => ((hU (E + h) x).2.sub (hU E x).2).congr_deriv (by ring))
      (continuous_const.mul (Ucont _)) 0 ?_ ?_ x
    · obtain ⟨a, b, c, d⟩ := hi (E + h); obtain ⟨a', b', c', d'⟩ := hi E
      simp only [U, a, c, a', c']; ring
    · obtain ⟨a, b, c, d⟩ := hi (E + h); obtain ⟨a', b', c', d'⟩ := hi E
      simp only [U', b, d, b', d']; ring
  -- closeness
  obtain ⟨Cp, hCp0, hCp⟩ := bound_on (y₁ E) pc
  obtain ⟨Cq, hCq0, hCq⟩ := bound_on (y₂ E) qc
  obtain ⟨CU, hCU0, hCU⟩ := bound_on (U E) (Ucont E)
  have close : ∀ h, 4 * Cp * Cq * |h| ≤ 1 → ∀ x ∈ Set.Icc (0:ℝ) 1,
      |U (E + h) x - U E x| ≤ 4 * Cp * Cq * CU * |h| := by
    intro h hh
    refine cont_close (fun x => U (E + h) x - U E x) (U E) (y₁ E) (y₂ E) ((Ucont _).sub (Ucont _)) h
      Cp Cq CU hCp hCq hCU hCp0 hCq0 hCU0 (fun x => ?_) hh
    rw [hdiff h x]
    simp only [add_sub_cancel]
  have hlim : ∀ r : ℝ → ℝ, Continuous r → Tendsto (fun h => ∫ s in (0:ℝ)..1, U (E + h) s * r s)
      (nhds 0) (nhds (∫ s in (0:ℝ)..1, U E s * r s)) := by
    intro r rc
    obtain ⟨Cr, hCr0, hCr⟩ := bound_on r rc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hev : ∀ᶠ h in nhds (0:ℝ), 4 * Cp * Cq * |h| ≤ 1 := by
      have : Tendsto (fun h : ℝ => 4 * Cp * Cq * |h|) (nhds 0) (nhds (4 * Cp * Cq * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    have hb : Tendsto (fun h : ℝ => 4 * Cp * Cq * CU * |h| * Cr) (nhds 0) (nhds 0) := by
      have : Tendsto (fun h : ℝ => 4 * Cp * Cq * CU * |h| * Cr) (nhds 0)
          (nhds (4 * Cp * Cq * CU * |0| * Cr)) :=
        ((continuous_const.mul continuous_abs).mul continuous_const).tendsto 0
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_ hb
    filter_upwards [hev] with h hh
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (f := fun s => U (E + h) s * r s)
      (g := fun s => U E s * r s)
      (((Ucont _).mul rc).intervalIntegrable _ _) (((Ucont _).mul rc).intervalIntegrable _ _)]
    refine int_bound _ _ 1 ⟨zero_le_one, le_rfl⟩ fun s hs => ?_
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (close h hh s hs) (hCr s hs) (abs_nonneg _) (by positivity)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hl := ((hlim (y₂ E) qc).const_mul ((y₁ E) 1)).sub ((hlim (y₁ E) pc).const_mul ((y₂ E) 1))
  have hl2 := hl.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have e : (-((y₂ E) 1 * (∫ s in (0:ℝ)..1, ((y₁ E) s + α * (y₂ E) s) * (y₁ E) s) -
        (y₁ E) 1 * ∫ s in (0:ℝ)..1, ((y₁ E) s + α * (y₂ E) s) * (y₂ E) s)) =
      (y₁ E) 1 * (∫ s in (0:ℝ)..1, U E s * (y₂ E) s) -
        (y₂ E) 1 * ∫ s in (0:ℝ)..1, U E s * (y₁ E) s := by
    simp only [U]; ring
  rw [e]
  refine hl2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [smul_eq_mul]
  have := hdiff h 1
  simp only [U] at this ⊢
  rw [this]
  simp_rw [mul_assoc (-h)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hh' : h ≠ 0 := hh
  field_simp
  ring

lemma V_symm (V : ℝ → ℝ) (hper : Function.Periodic V 1)
    (hs : ∀ x ∈ Set.Ioo (0 : ℝ) (1/2), V (x+1/2) = V (1/2-x)) (x : ℝ) : V (1 - x) = V x := by
  have key : ∀ t : ℝ, V (1/2 + t) = V (1/2 - t) := by
    intro t
    set n : ℤ := ⌊t + 1/2⌋ with hn
    have h1 := Int.floor_le (t + 1/2)
    have h2 := Int.lt_floor_add_one (t + 1/2)
    set t' := t - n with ht'
    have hp := hper.int_mul n
    have e1 : V (1/2 + t) = V (1/2 + t') := by
      rw [show 1/2 + t = (1/2 + t') + n * 1 by rw [ht']; ring, hp]
    have e2 : V (1/2 - t) = V (1/2 - t') := by
      rw [show 1/2 - t = (1/2 - t') - n * 1 by rw [ht']; ring, hp.sub_eq]
    rw [e1, e2]
    have ht1 : -(1/2) ≤ t' := by rw [ht']; linarith
    have ht2 : t' < 1/2 := by rw [ht']; linarith
    rcases lt_trichotomy t' 0 with h | h | h
    · rcases eq_or_lt_of_le ht1 with h' | h'
      · rw [← h']; norm_num
        have := hper 0; norm_num at this; exact this.symm
      · have := hs (-t') ⟨by linarith, by linarith⟩
        rw [show -t' + 1/2 = 1/2 - t' by ring, show 1/2 - -t' = 1/2 + t' by ring] at this
        exact this.symm
    · rw [h]; norm_num
    · have := hs t' ⟨h, ht2⟩
      rwa [add_comm] at this
  have := key (1/2 - x)
  rw [show 1/2 + (1/2 - x) = 1 - x by ring, show 1/2 - (1/2 - x) = x by ring] at this
  exact this

lemma exists_ne (q : ℝ → ℝ) (hq : HasDerivAt q 1 0) (h0 : q 0 = 0) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, 0 < q c ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ c ∈ Set.Icc (0:ℝ) 1, q c = 0 := fun c hc => by
    have := hcon c hc; nlinarith [sq_nonneg (q c)]
  have h1 := hq.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ => t⁻¹ • (q (0 + t) - q 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, hz t ⟨ht.1.le, ht.2.le⟩, h0]; simp
  have := tendsto_nhds_unique h1 h2
  norm_num at this

lemma quad_int (p q : ℝ → ℝ) (pc : Continuous p) (qc : Continuous q) (c1 c2 c3 : ℝ) :
    ∫ s in (0:ℝ)..1, (c1 * (p s * p s) + c2 * (p s * q s) + c3 * (q s * q s)) =
      c1 * (∫ s in (0:ℝ)..1, p s * p s) + c2 * (∫ s in (0:ℝ)..1, p s * q s) +
        c3 * ∫ s in (0:ℝ)..1, q s * q s := by
  have i1 : IntervalIntegrable (fun s => p s * p s) MeasureTheory.volume 0 1 :=
    (pc.mul pc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => p s * q s) MeasureTheory.volume 0 1 :=
    (pc.mul qc).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => q s * q s) MeasureTheory.volume 0 1 :=
    (qc.mul qc).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((i1.const_mul c1).add (i2.const_mul c2)) (i3.const_mul c3),
    intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end P283077

open P283077 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_283077.main := by
  intro V hV hper hs y₁ z₁ y₂ z₂ h1 h2 hi α E hlt
  rw [(has_deriv V y₁ z₁ y₂ z₂ h1 h2 hi α E).deriv]
  intro hD
  obtain ⟨i1, i2, i3, i4⟩ := hi E
  set p := y₁ E with hp
  set q := y₂ E with hq
  set a := p 1 with ha
  set b := q 1 with hb
  have pc : Continuous p := continuous_iff_continuousAt.mpr fun x => (h1 E x).1.continuousAt
  have qc : Continuous q := continuous_iff_continuousAt.mpr fun x => (h2 E x).1.continuousAt
  have hW : ∀ x, p x * z₂ E x - z₁ E x * q x = 1 :=
    wronskian V E p (z₁ E) q (z₂ E) (h1 E) (h2 E) (by rw [i1, i2, i3, i4]; ring)
  -- reflection
  have hVs := V_symm V hper hs
  set R : ℝ → ℝ := fun x => q (1 - x) with hR
  have hRd : ∀ x, HasDerivAt R (-z₂ E (1 - x)) x := by
    intro x
    have := (h2 E (1 - x)).1.comp x ((hasDerivAt_id x).const_sub 1)
    exact this.congr_deriv (by simp)
  have hRd' : ∀ x, HasDerivAt (fun x => -z₂ E (1 - x)) ((V x - E) * R x) x := by
    intro x
    have := ((h2 E (1 - x)).2.comp x ((hasDerivAt_id x).const_sub 1)).neg
    refine this.congr_deriv ?_
    simp only [hR, hVs x]; ring
  have hrefl : ∀ x, R x = b * p x - a * q x := by
    intro x
    have hu := vc V E p (z₁ E) q (z₂ E) (fun x => R x - (b * p x - a * q x))
      (fun x => -z₂ E (1 - x) - (b * z₁ E x - a * z₂ E x)) (fun _ => 0) (h1 E) (h2 E) hW
      (fun x => (hRd x).sub (((h1 E x).1.const_mul b).sub ((h2 E x).1.const_mul a)))
      (fun x => ((hRd' x).sub (((h1 E x).2.const_mul b).sub ((h2 E x).2.const_mul a))).congr_deriv
        (by ring))
      continuous_const 1 (by simp only [hR, sub_self, i3, ha, hb]; ring)
      (by have := hW 1; simp only [sub_self, i4]; rw [← ha, ← hb] at *; linarith) x
    simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, sub_zero] at hu
    linarith
  have Q := quad_int p q pc qc
  set I11 := ∫ s in (0:ℝ)..1, p s * p s
  set I12 := ∫ s in (0:ℝ)..1, p s * q s
  set I22 := ∫ s in (0:ℝ)..1, q s * q s
  have E1 : b * (I11 + α * I12) - a * (I12 + α * I22) = 0 := by
    have e1 := Q 1 α 0
    have e2 := Q 0 1 α
    have f1 : (∫ s in (0:ℝ)..1, (p s + α * q s) * p s) =
        ∫ s in (0:ℝ)..1, (1 * (p s * p s) + α * (p s * q s) + 0 * (q s * q s)) :=
      intervalIntegral.integral_congr fun s _ => by ring
    have f2 : (∫ s in (0:ℝ)..1, (p s + α * q s) * q s) =
        ∫ s in (0:ℝ)..1, (0 * (p s * p s) + 1 * (p s * q s) + α * (q s * q s)) :=
      intervalIntegral.integral_congr fun s _ => by ring
    rw [f1, e1] at hD
    rw [f2, e2] at hD
    linarith
  have hK1 : (∫ s in (0:ℝ)..1, R s * R s) = I22 := by
    have := intervalIntegral.integral_comp_sub_left (fun x => q x * q x) (a := (0:ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at this
    exact this
  have hK2 : (∫ s in (0:ℝ)..1, R s * R s) = b ^ 2 * I11 + (-2 * a * b) * I12 + a ^ 2 * I22 := by
    rw [← Q]
    exact intervalIntegral.integral_congr fun s _ => by
      rw [hrefl s]; ring
  have N : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      0 ≤ b ^ 2 * I11 + (2 * ε * b * (1 - ε * a)) * I12 + (1 - ε * a) ^ 2 * I22 := by
    intro ε hε
    rw [← Q]
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ => ?_
    have : b ^ 2 * (p s * p s) + 2 * ε * b * (1 - ε * a) * (p s * q s) +
        (1 - ε * a) ^ 2 * (q s * q s) = (q s + ε * R s) ^ 2 := by
      rw [hrefl s]; rcases hε with h | h <;> subst h <;> ring
    rw [this]; exact sq_nonneg _
  have N1 := N 1 (Or.inl rfl)
  have N2 := N (-1) (Or.inr rfl)
  have hpos : 0 < I22 := by
    obtain ⟨c, hc, hc2⟩ := exists_ne q (by have := (h2 E 0).1; rwa [i4] at this) i3
    exact intervalIntegral.integral_pos zero_lt_one (qc.mul qc).continuousOn
      (fun x _ => mul_self_nonneg _) ⟨c, hc, by nlinarith⟩
  -- J2 = b I12 - a I22, |J2| ≤ I22 and I22 = -(a + α b) J2
  set J2 := b * I12 - a * I22
  have hJ : |J2| ≤ I22 := by
    rw [abs_le]; constructor <;> nlinarith
  have hI : I22 = -(a + α * b) * J2 := by
    have := hK1.symm.trans hK2
    linear_combination this + b * E1
  have : I22 ≤ |a + α * b| * I22 := by
    calc I22 = -(a + α * b) * J2 := hI
      _ ≤ |-(a + α * b) * J2| := le_abs_self _
      _ = |a + α * b| * |J2| := by rw [abs_mul, abs_neg]
      _ ≤ |a + α * b| * I22 := mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
  nlinarith
