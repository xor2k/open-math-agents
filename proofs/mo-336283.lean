import OMAStatements.S_mo_336283

namespace OMA.Proof_mo_336283

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem ae_tendsto_of_summable_dist {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (h : Summable (fun n ↦ dist (f n) g)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  let e (n : ℕ) : Lp ℝ 2 μ := f n - g
  have hs : Summable (fun n ↦ ‖e n‖) := by
    simpa only [e, dist_eq_norm] using h
  have he : ∑' n, eLpNorm (e n) 2 μ ≠ ∞ := by
    simpa only [Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have hnorm := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun n ↦ Lp.aestronglyMeasurable (e n)) he
  filter_upwards [hnorm, ae_all_iff.2 (fun n ↦ Lp.coeFn_sub (f n) g)] with x hx hxe
  change ∀ n, e n x = f n x - g x at hxe
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, hxe] using hx.tendsto_atTop_zero

set_option maxHeartbeats 600000 in
private theorem exists_jointly_measurable {Ω X : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {U : Ω → Lp ℝ 2 μ}
    (hU : Measurable[_, borel (Lp ℝ 2 μ)] U) :
    ∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x ↦ u (ω, x)) =ᵐ[μ] U ω := by
  classical
  let : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let d : ℕ → Lp ℝ 2 μ := TopologicalSpace.denseSeq _
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  -- The first dense point in each ball gives a measurable index.
  have hex (n : ℕ) (ω : Ω) : ∃ k, dist (U ω) (d k) < r n :=
    Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq _) _ _ (by dsimp [r]; positivity)
  let k (n : ℕ) (ω : Ω) := Nat.find (hex n ω)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (hex n) fun i ↦ hU (Metric.isOpen_ball (x := d i) (ε := r n)).measurableSet
  let rep (i : ℕ) : X → ℝ := (Lp.aestronglyMeasurable (d i)).mk (d i)
  have hrep (i : ℕ) : Measurable (rep i) :=
    (Lp.aestronglyMeasurable (d i)).stronglyMeasurable_mk.measurable
  have herep (i : ℕ) : rep i =ᵐ[μ] d i := (Lp.aestronglyMeasurable (d i)).ae_eq_mk.symm
  let f (n : ℕ) (z : Ω × X) := rep (k n z.1) z.2
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_from_prod_countable_right (f := fun z : ℕ × X ↦ rep z.1 z.2) hrep).comp
      (((hk n).comp measurable_fst).prodMk measurable_snd)
  -- The limsup agrees with the pointwise limit almost everywhere in each section.
  let u (z : Ω × X) := limsup (fun n ↦ f n z) atTop
  refine ⟨u, Measurable.limsup hf, fun ω ↦ ?_⟩
  have hsum : Summable (fun n ↦ dist (d (k n ω)) (U ω)) := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).of_nonneg_of_le (fun _ ↦ dist_nonneg) ?_
    intro n
    rw [dist_comm]
    exact (Nat.find_spec (hex n ω)).le
  filter_upwards [ae_tendsto_of_summable_dist hsum, ae_all_iff.2 (fun n ↦ herep (k n ω))]
    with x hx hrx
  change limsup (fun n ↦ rep (k n ω) x) atTop = U ω x
  rw [show (fun n ↦ rep (k n ω) x) = (fun n ↦ d (k n ω) x) from funext hrx]
  exact hx.limsup_eq

end OMA.Proof_mo_336283

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_336283.main := by
  intro Ω X _ _ μ _ _ U hU
  obtain ⟨u, hu, hue⟩ := Proof_mo_336283.exists_jointly_measurable hU
  refine ⟨⟨u, hu, hue⟩, ?_⟩
  have event {s : Set ℝ} (hs : MeasurableSet s) :
      MeasurableSet {ω | ∀ᵐ x ∂μ, U ω x ∈ s} := by
    have heq : {ω | ∀ᵐ x ∂μ, U ω x ∈ s} = {ω | ∀ᵐ x ∂μ, u (ω, x) ∈ s} := by
      ext ω
      exact Filter.eventually_congr <| (hue ω).symm.mono fun x hx ↦
        Iff.of_eq (congrArg (· ∈ s) hx)
    rw [heq]
    change MeasurableSet ((fun ω ↦ μ (Prod.mk ω ⁻¹' (u ⁻¹' s)ᶜ)) ⁻¹' {0})
    exact (measurable_measure_prodMk_left (hu hs).compl) (measurableSet_singleton 0)
  exact ⟨event measurableSet_Ici, fun c ↦ event (measurableSet_Iio (a := c))⟩
