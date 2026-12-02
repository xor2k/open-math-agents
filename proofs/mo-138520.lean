import OMAStatements.S_mo_138520

/-!
# First-exit tests for supermartingales

The two trajectories pass the conditional exit test even though their mean increases at time 1.
The continuous-path estimates use attainment of the interval boundary and stability of the
exit under rounding the start from the right.
-/

open Set Filter MeasureTheory ExitSupermartingale SpatialExit
open scoped ENNReal Topology

namespace OMA.Mo138520

private theorem single_jump (c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    ContinuousWithinAt (fun r => if r < c then 0 else g r) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (fun r => if r < c then 0 else g r) (𝓝[<] t) (𝓝 l) := by
  constructor
  · by_cases ht : t < c
    · have hconst : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici t) t :=
        continuousWithinAt_const
      refine hconst.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with r hr
      exact if_pos (mem_Iio.mp hr)
    · refine hg.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [eventually_mem_nhdsWithin (a := t) (s := Ici t)] with r hr
      exact if_neg (not_lt.mpr ((le_of_not_gt ht).trans (mem_Ici.mp hr)))
  · by_cases ht : t ≤ c
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (a := t) (s := Iio t)] with r hr
      exact (if_pos ((mem_Iio.mp hr).trans_le ht)).symm
    · refine ⟨g t, hg.continuousWithinAt.tendsto.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with r hr
      exact (if_neg (not_lt.mpr (mem_Ioi.mp hr).le)).symm

private theorem trajectory_cadlag (h : Bool) (t : ℝ) :
    ContinuousWithinAt (trajectory h) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (trajectory h) (𝓝[<] t) (𝓝 l) := by
  cases h
  · exact single_jump 2 (fun r => 1 - r) (continuous_const.sub continuous_id) t
  · exact single_jump 1 (fun r => 1 - max 0 (r - 2))
      (continuous_const.sub (continuous_const.max (continuous_id.sub continuous_const))) t

private theorem first_exit_least (h : Bool) (s a b : ℝ) :
    IsLeast (exitSet h s a b) (firstExit h s a b) := by
  let E := exitSet h s a b
  let v := max (max s 2) (3 - a)
  have hv : v ∈ E := by
    have hs : s ≤ v := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ v := (le_max_right _ _).trans (le_max_left _ _)
    have ha : 3 - a ≤ v := le_max_right _ _
    refine ⟨hs, Or.inl ?_⟩
    cases h
    · simp [trajectory, not_lt.mpr h2]
      linarith
    · have h1 : (1 : ℝ) ≤ v := by linarith
      simp [trajectory, not_lt.mpr h1, max_eq_right (sub_nonneg.mpr h2)]
      linarith
  have hne : E.Nonempty := ⟨v, hv⟩
  have hbb : BddBelow E := ⟨s, fun _ ht => ht.1⟩
  have hLower : ∀ t ∈ E, sInf E ≤ t := fun _ ht => csInf_le hbb ht
  have : (𝓝[E] (sInf E)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hne hbb)
  have hlim : Tendsto (trajectory h) (𝓝[E] (sInf E)) (𝓝 (trajectory h (sInf E))) :=
    (trajectory_cadlag h (sInf E)).1.mono hLower
  have hout : trajectory h (sInf E) ∈ (Ioo a b)ᶜ := by
    apply isOpen_Ioo.isClosed_compl.mem_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin (a := sInf E) (s := E)] with t ht
    exact fun hi => ht.2.elim (fun ha => (not_le.mpr hi.1) ha) (fun hb => (not_le.mpr hi.2) hb)
  refine ⟨⟨le_csInf hne (fun t ht => ht.1), ?_⟩, hLower⟩
  simpa only [firstExit, E, mem_compl_iff, mem_Ioo, not_and_or, not_lt] using hout

private theorem trajectory_zero (h : Bool) {s : ℝ} (hs : s < 1) :
    trajectory h s = 0 := by
  cases h
  · have hs' : s < 2 := by linarith
    simp [trajectory, hs']
  · simp [trajectory, hs]

private theorem trajectory_true_le_one (t : ℝ) : trajectory true t ≤ 1 := by
  by_cases ht : t < 1
  · norm_num [trajectory, ht]
  · simp [trajectory, ht]

private theorem trajectory_antitone (h : Bool) : AntitoneOn (trajectory h) (Ici 1) := by
  intro s hs t _ hst
  cases h
  · by_cases ht : t < 2
    · simp [trajectory, ht, hst.trans_lt ht]
    · by_cases hs' : s < 2
      · simp [trajectory, ht, hs']
        linarith
      · simpa [trajectory, ht, hs'] using sub_le_sub_left hst (1 : ℝ)
  · have hs' : (1 : ℝ) ≤ s := hs
    have ht' : (1 : ℝ) ≤ t := hs'.trans hst
    simpa [trajectory, not_lt.mpr hs', not_lt.mpr ht'] using
      sub_le_sub_left (max_le_max le_rfl (sub_le_sub_right hst (2 : ℝ))) (1 : ℝ)

private theorem early_exit_mean (s a b : ℝ) (hs : s < 1) :
    trajectory false (firstExit false s a b) + trajectory true (firstExit true s a b) ≤ 0 := by
  by_cases h0 : (0 : ℝ) ∈ Ioo a b
  · have h2 : 2 ≤ firstExit false s a b := by
      by_contra! h2
      have hout := (first_exit_least false s a b).1.2
      rw [show trajectory false (firstExit false s a b) = 0 by simp [trajectory, h2]] at hout
      exact hout.elim (not_le.mpr h0.1) (not_le.mpr h0.2)
    have hLoss : trajectory false (firstExit false s a b) ≤ -1 := by
      simp [trajectory, not_lt.mpr h2]
      linarith
    linarith [trajectory_true_le_one (firstExit true s a b)]
  · have hfirst (h : Bool) : firstExit h s a b = s := by
      have hleast := first_exit_least h s a b
      have hout : trajectory h s ≤ a ∨ b ≤ trajectory h s := by
        rw [trajectory_zero h hs]
        simpa only [mem_Ioo, not_and_or, not_lt] using h0
      exact le_antisymm (hleast.2 ⟨le_rfl, hout⟩) hleast.1.1
    simp [hfirst, trajectory_zero _ hs]

private theorem natural_before {s : ℝ} (hs : s < 1) : naturalObservation s = ⊥ := by
  apply bot_unique
  refine iSup_le (fun t => ?_)
  have hz : (fun h => trajectory h (t : ℝ)) = fun _ => 0 :=
    funext (fun h => trajectory_zero h ((mem_Iic.mp t.2).trans_lt hs))
  simp [hz]

private theorem natural_after {s : ℝ} (hs : 1 ≤ s) : naturalObservation s = ⊤ := by
  have hinj : Function.Injective (fun h => trajectory h 1) := by
    intro x y
    cases x <;> cases y <;> norm_num [trajectory]
  have htop : MeasurableSpace.comap (fun h => trajectory h 1) (borel ℝ) = ⊤ := by
    refine top_unique (fun E _ => MeasurableSpace.measurableSet_comap.mpr ?_)
    refine ⟨(fun h => trajectory h 1) '' E, ?_, hinj.preimage_image E⟩
    exact ((Set.toFinite E).image _).measurableSet
  apply top_unique
  rw [← htop]
  exact le_iSup (fun t : Iic s => MeasurableSpace.comap (fun h => trajectory h t) (borel ℝ))
    ⟨1, hs⟩

private instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, Measure.smul_apply, Measure.add_apply, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

private theorem integral_fairCoin (f : Bool → ℝ) : (∫ h, f h ∂fairCoin) = (f false + f true) / 2 := by
  rw [fairCoin, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp [smul_eq_mul, div_eq_inv_mul]

private theorem exit_condExp (s a b : ℝ) :
    fairCoin[(fun h => trajectory h (firstExit h s a b))|naturalObservation s] ≤ᵐ[fairCoin]
      fun h => trajectory h s := by
  let payoff (h : Bool) := trajectory h (firstExit h s a b)
  change fairCoin[payoff | naturalObservation s] ≤ᵐ[fairCoin] fun h => trajectory h s
  by_cases hs : s < 1
  · rw [natural_before hs, condExp_bot, integral_fairCoin]
    exact Eventually.of_forall fun h => by
      change (payoff false + payoff true) / 2 ≤ trajectory h s
      rw [trajectory_zero h hs]
      exact div_nonpos_of_nonpos_of_nonneg (early_exit_mean s a b hs) (by norm_num)
  · have h1 : 1 ≤ s := le_of_not_gt hs
    rw [natural_after h1]
    have hm : (⊤ : MeasurableSpace Bool) ≤ Bool.instMeasurableSpace := le_rfl
    have hpayoff : Integrable payoff fairCoin :=
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure (by simp)
    rw [condExp_of_stronglyMeasurable hm (measurable_of_countable payoff).stronglyMeasurable hpayoff]
    exact Eventually.of_forall fun h => by
      have hExit := (first_exit_least h s a b).1.1
      exact trajectory_antitone h h1 (h1.trans hExit) hExit

private theorem stopped_mean_rises (σ : ℕ → Bool → ℝ)
    (large : ∀ h, Tendsto (fun n => σ n h) atTop atTop) :
    ∃ n, (∫ h, trajectory h (min 0 (σ n h)) ∂fairCoin) <
      ∫ h, trajectory h (min 1 (σ n h)) ∂fairCoin := by
  obtain ⟨n, hn0, hn1⟩ := ((tendsto_atTop.1 (large false) 1).and
    (tendsto_atTop.1 (large true) 1)).exists
  refine ⟨n, ?_⟩
  rw [integral_fairCoin, integral_fairCoin]
  simp only [min_eq_left (le_trans zero_le_one hn0), min_eq_left (le_trans zero_le_one hn1),
    min_eq_left hn0, min_eq_left hn1]
  norm_num [trajectory]

private theorem exit_start_lt {x : ℝ → ℝ} {a b s u : ℝ}
    (hExit : IsExit x a b s u) (hInside : x s ∈ Ioo a b) : s < u :=
  hExit.1.lt_of_ne (fun h => hExit.2.1 (h ▸ hInside))

private theorem rounded_exit (x : ℝ → ℝ) (a b s u : ℝ) (hExit : IsExit x a b s u)
    (hInside : x s ∈ Ioo a b) (round : ℕ → ℝ) (hRound : Tendsto round atTop (𝓝 s))
    (hAfter : ∀ k, s ≤ round k) :
    ∀ᶠ k in atTop, IsExit x a b (round k) u ∧ x (round k) ∈ Ioo a b := by
  filter_upwards [hRound.eventually (Iio_mem_nhds (exit_start_lt hExit hInside))] with k hk
  have hu : round k < u := mem_Iio.mp hk
  exact ⟨⟨hu.le, hExit.2.1, fun t ht => hExit.2.2 t ⟨(hAfter k).trans ht.1, ht.2⟩⟩,
    hExit.2.2 (round k) ⟨hAfter k, hu⟩⟩

private theorem continuous_exit (x : ℝ → ℝ) (hx : Continuous x) (a b s u : ℝ)
    (hExit : IsExit x a b s u) (hInside : x s ∈ Ioo a b) :
    x u ∈ Icc a b ∧ (x u = a ∨ x u = b) := by
  have hsu := exit_start_lt hExit hInside
  have hclosure : u ∈ closure (Ico s u) := by
    rw [closure_Ico hsu.ne]
    exact ⟨hsu.le, le_rfl⟩
  have : (𝓝[Ico s u] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hmem : x u ∈ Icc a b := by
    apply isClosed_Icc.mem_of_tendsto (hx.continuousWithinAt : ContinuousWithinAt x (Ico s u) u)
    filter_upwards [eventually_mem_nhdsWithin (a := u) (s := Ico s u)] with t ht
    exact Ioo_subset_Icc_self (hExit.2.2 t ht)
  refine ⟨hmem, ?_⟩
  by_contra! h
  exact hExit.2.1 ⟨hmem.1.lt_of_ne h.1.symm, hmem.2.lt_of_ne h.2⟩

private theorem exit_width (x : ℝ → ℝ) (a b s t u δ : ℝ) (hExit : IsExit x a b s u)
    (hStart : s ≤ t) (hEnd : t ≤ u) (hBoundary : x u ∈ Icc a b)
    (hWidth : b - a ≤ δ) : |x u - x t| ≤ δ := by
  have ht : x t ∈ Icc a b := by
    rcases hEnd.lt_or_eq with h | rfl
    · exact Ioo_subset_Icc_self (hExit.2.2 t ⟨hStart, h⟩)
    · exact hBoundary
  rcases ht with ⟨hta, htb⟩
  rcases hBoundary with ⟨hua, hub⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem finite_crossings (x : ℝ → ℝ) (s t ε : ℝ) (hε : 0 < ε)
    (hx : ContinuousOn x (Icc s t)) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (hStep : ∀ k, ε ≤ |x (clock (k + 1)) - x (clock k)|) :
    ¬ ∀ k, clock k ∈ Icc s t := by
  intro hMem
  let l := ⨆ k, clock k
  have hBdd : BddAbove (range clock) := ⟨t, by
    rintro _ ⟨k, rfl⟩
    exact (hMem k).2⟩
  have hlim : Tendsto clock atTop (𝓝 l) := tendsto_atTop_ciSup hClock hBdd
  have hAll := Eventually.of_forall (f := atTop) hMem
  have hl : l ∈ Icc s t := isClosed_Icc.mem_of_tendsto hlim hAll
  have hxlim : Tendsto (fun k => x (clock k)) atTop (𝓝 (x l)) :=
    (hx l hl).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, hAll⟩)
  have hdiff : Tendsto (fun k => |x (clock (k + 1)) - x (clock k)|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, Function.comp_apply] using
      ((hxlim.comp (tendsto_add_atTop_nat 1)).sub hxlim).abs
  exact hε.not_ge (ge_of_tendsto hdiff (Eventually.of_forall hStep))

private theorem approximate_mean (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) (hg : Integrable g μ)
    (hApprox : ∀ δ : ℝ, 0 < δ → ∃ h : Ω → ℝ, Integrable h μ ∧
      (∀ᵐ ω ∂μ, |g ω - h ω| ≤ δ) ∧ (∫ ω, h ω ∂μ) ≤ ∫ ω, f ω ∂μ) :
    (∫ ω, g ω ∂μ) ≤ ∫ ω, f ω ∂μ := by
  have hb (δ : ℝ) (hδ : 0 < δ) :
      (∫ ω, g ω ∂μ) ≤ (∫ ω, f ω ∂μ) + μ.real univ * δ := by
    obtain ⟨h, hi, hClose, hMean⟩ := hApprox δ hδ
    have hPoint : g ≤ᵐ[μ] fun ω => h ω + δ := hClose.mono fun ω hw => by
      have hDiff := (abs_le.mp hw).2
      change g ω ≤ h ω + δ
      linarith
    calc
      (∫ ω, g ω ∂μ) ≤ ∫ ω, h ω + δ ∂μ :=
        integral_mono_ae hg (hi.add (integrable_const δ)) hPoint
      _ = (∫ ω, h ω ∂μ) + μ.real univ * δ := by
        rw [integral_add hi (integrable_const δ), integral_const, smul_eq_mul]
      _ ≤ (∫ ω, f ω ∂μ) + μ.real univ * δ := add_le_add hMean le_rfl
  have hlim : Tendsto (fun δ : ℝ => (∫ ω, f ω ∂μ) + μ.real univ * δ)
      (𝓝[>] 0) (𝓝 (∫ ω, f ω ∂μ)) := by
    have hc : Continuous (fun δ : ℝ => (∫ ω, f ω ∂μ) + μ.real univ * δ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero, add_zero] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with δ hδ
  exact hb δ hδ

/-- The discrete induction suggested in MathOverflow question 138520 applies to the
expectations stopped at `min k (N ω)`, and domination permits passage to the limit. -/
private theorem stopped_ladder_mean (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (N : Ω → ℕ) (hN : Measurable N)
    (hY : ∀ k, Integrable (Y k) μ) (B : Ω → ℝ) (hB : Integrable B μ)
    (hBound : ∀ k ω, |Y k ω| ≤ B ω)
    (hStep : ∀ k, (∫ ω in {ω | k < N ω}, Y (k + 1) ω ∂μ) ≤
      ∫ ω in {ω | k < N ω}, Y k ω ∂μ) :
    (∫ ω, Y (N ω) ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ := by
  classical
  let A (k : ℕ) : Set Ω := {ω | k < N ω}
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_lt measurable_const hN
  let Z (k : ℕ) (ω : Ω) : ℝ := Y (min k (N ω)) ω
  have hZ0 : Z 0 = Y 0 := by
    funext ω
    simp [Z]
  have hZsucc (k : ℕ) : Z (k + 1) = (A k).piecewise (Y (k + 1)) (Z k) := by
    funext ω
    by_cases h : ω ∈ A k
    · have hlt : k < N ω := h
      simp [Z, h, min_eq_left (Nat.succ_le_of_lt hlt)]
    · have hle : N ω ≤ k := le_of_not_gt h
      simp [Z, h, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ k))]
  have hZi (k : ℕ) : Integrable (Z k) μ := by
    induction k with
    | zero => rw [hZ0]; exact hY 0
    | succ k ih =>
      rw [hZsucc]
      exact Integrable.piecewise (hA k) (hY (k + 1)).integrableOn ih.integrableOn
  have hZstep (k : ℕ) : (∫ ω, Z (k + 1) ω ∂μ) ≤ ∫ ω, Z k ω ∂μ := by
    have hHere : EqOn (Z k) (Y k) (A k) := by
      intro ω hw
      have hlt : k < N ω := hw
      simp [Z, min_eq_left hlt.le]
    rw [hZsucc, integral_piecewise (hA k) (hY (k + 1)).integrableOn (hZi k).integrableOn,
      ← integral_add_compl (hA k) (hZi k), setIntegral_congr_fun (hA k) hHere]
    exact add_le_add (hStep k) le_rfl
  have hlim : Tendsto (fun k => ∫ ω, Z k ω ∂μ) atTop (𝓝 (∫ ω, Y (N ω) ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence B (fun k => (hZi k).aestronglyMeasurable)
      hB (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · simpa only [Z, Real.norm_eq_abs] using hBound (min k (N ω)) ω
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (N ω)] with k hk
      simp [Z, min_eq_right hk]
  have hAnti : Antitone (fun k : ℕ => ∫ ω, Z k ω ∂μ) := antitone_nat_of_succ_le hZstep
  apply le_of_tendsto' hlim
  intro k
  simpa only [hZ0] using hAnti (Nat.zero_le k)

private theorem exit_unique {x : ℝ → ℝ} {a b s u v : ℝ}
    (hu : IsExit x a b s u) (hv : IsExit x a b s v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact (hu.2.1 (hv.2.2 u ⟨hu.1, h⟩)).elim
  · exact h
  · exact (hv.2.1 (hu.2.2 v ⟨hv.1, h⟩)).elim

private theorem norm_insideValue_le {a b anchor v : ℝ}
    (h : anchor ∈ Ioo a b → v ∈ Icc a b) :
    ‖insideValue a b anchor v‖ ≤ max |a| |b| := by
  by_cases ha : anchor ∈ Ioo a b
  · simpa only [insideValue, if_pos ha, Real.norm_eq_abs] using
      abs_le_max_abs_abs (h ha).1 (h ha).2
  · simp only [insideValue, if_neg ha, norm_zero]
    exact (abs_nonneg a).trans (le_max_left _ _)

private theorem rounded_exit_mean (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : ℝ → Ω → ℝ) (a b : ℝ) (S U : Ω → ℝ)
    (roundStart roundExit : ℕ → Ω → ℝ)
    (hPath : ∀ᵐ ω ∂μ,
      Continuous (fun t => X t ω) ∧ X (S ω) ω ∈ Ioo a b ∧
      IsExit (fun t => X t ω) a b (S ω) (U ω) ∧
      Tendsto (fun k => roundStart k ω) atTop (𝓝 (S ω)) ∧
      (∀ k, S ω ≤ roundStart k ω) ∧
      ∀ k, IsExit (fun t => X t ω) a b (roundStart k ω) (roundExit k ω))
    (hStartMeas : ∀ k, AEStronglyMeasurable
      (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω)) μ)
    (hExitMeas : ∀ k, AEStronglyMeasurable
      (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω)) μ)
    (hMeans : ∀ k, (∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω) ∂μ) ≤
      ∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω) ∂μ) :
    (∫ ω, X (U ω) ω ∂μ) ≤ ∫ ω, X (S ω) ω ∂μ := by
  let F (k : ℕ) (ω : Ω) := insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω)
  let G (k : ℕ) (ω : Ω) := insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω)
  let B : Ω → ℝ := fun _ => max |a| |b|
  have hB : Integrable B μ := integrable_const _
  have hRounded : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      X (roundStart k ω) ω ∈ Ioo a b ∧ roundExit k ω = U ω := by
    filter_upwards [hPath] with ω hω
    rcases hω with ⟨_, hIn, hExit, hRound, hAfter, hEach⟩
    filter_upwards [rounded_exit (fun t => X t ω) a b (S ω) (U ω) hExit hIn
      (fun k => roundStart k ω) hRound hAfter] with k hk
    exact ⟨hk.2, exit_unique (hEach k) hk.1⟩
  have hFBound (k : ℕ) : ∀ᵐ ω ∂μ, ‖F k ω‖ ≤ B ω :=
    Eventually.of_forall fun _ => norm_insideValue_le (fun hi => Ioo_subset_Icc_self hi)
  have hGBound (k : ℕ) : ∀ᵐ ω ∂μ, ‖G k ω‖ ≤ B ω := by
    filter_upwards [hPath] with ω hω
    rcases hω with ⟨hx, _, _, _, _, hEach⟩
    exact norm_insideValue_le fun ha =>
      (continuous_exit _ hx a b (roundStart k ω) (roundExit k ω) (hEach k) ha).1
  have hFLim : ∀ᵐ ω ∂μ, Tendsto (fun k => F k ω) atTop (𝓝 (X (S ω) ω)) := by
    filter_upwards [hPath, hRounded] with ω hω hr
    rcases hω with ⟨hx, _, _, hRound, _, _⟩
    refine (hx.continuousAt.tendsto.comp hRound).congr' ?_
    filter_upwards [hr] with k hk
    simp only [F, Function.comp_apply, insideValue, if_pos hk.1]
  have hGLim : ∀ᵐ ω ∂μ, Tendsto (fun k => G k ω) atTop (𝓝 (X (U ω) ω)) := by
    filter_upwards [hRounded] with ω hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with k hk
    simp only [G, insideValue, if_pos hk.1, hk.2]
  exact le_of_tendsto_of_tendsto'
    (tendsto_integral_of_dominated_convergence B hExitMeas hB hGBound hGLim)
    (tendsto_integral_of_dominated_convergence B hStartMeas hB hFBound hFLim) hMeans

end OMA.Mo138520

open OMA.Mo138520 in
theorem OMA.solution : type_of% @OMA.S_mo_138520.main := by
  exact ⟨trajectory_cadlag, first_exit_least, exit_condExp, stopped_mean_rises,
    rounded_exit, continuous_exit, exit_width, finite_crossings, approximate_mean,
    stopped_ladder_mean, rounded_exit_mean⟩
