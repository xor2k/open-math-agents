import OMAStatements.S_mo_255625
import Mathlib

open MeasureTheory Set OMA.S_mo_255625

theorem OMA.solution : type_of% @OMA.S_mo_255625.main := by
  intro d e p g B hp hpi h1 hb hgi hmg hm hfr
  set q : Space d → ℝ := fun t => (∫ y, (B.indicator p) (t, y)) / marginal p t with hq
  have cont_int : ∀ A : Set (Space d × Space e), MeasurableSet A →
      (∀ t : Space d, ∀ᵐ y : Space e ∂volume, (t, y) ∉ frontier A) →
      Continuous (fun t : Space d => ∫ y, A.indicator p (t, y)) := by
    intro A hA hfA
    rw [continuous_iff_continuousAt]
    intro t0
    refine continuousAt_of_dominated (bound := g) ?_ ?_ hgi ?_
    · exact Filter.Eventually.of_forall (fun t => by
        have hpt : Continuous (fun y : Space e => p (t, y)) := hp.comp (by fun_prop)
        have : (fun y : Space e => A.indicator p (t, y)) = Set.indicator {y | (t, y) ∈ A} (fun y => p (t, y)) := by
          ext y; by_cases h : (t, y) ∈ A <;> simp [Set.indicator, h]
        rw [this]
        exact hpt.aestronglyMeasurable.indicator (measurable_prodMk_left hA))
    · exact Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun y => by
        by_cases h : (t, y) ∈ A
        · simp only [Set.indicator, h, if_true]
          rw [Real.norm_of_nonneg (hb t y).1]; exact (hb t y).2
        · simp only [Set.indicator, h, if_false, norm_zero]
          exact (hb t y).1.trans (hb t y).2))
    · filter_upwards [hfA t0] with y hy
      have hcp : ContinuousAt (fun t : Space d => p (t, y)) t0 := (hp.comp (by fun_prop)).continuousAt
      by_cases hi : (t0, y) ∈ interior A
      · have hev : ∀ᶠ t in nhds t0, (t, y) ∈ A :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually
            (mem_interior_iff_mem_nhds.1 hi)).mono (fun t ht => ht)
        refine hcp.congr ?_
        filter_upwards [hev] with t ht
        simp [Set.indicator, ht]
      · have hc : (t0, y) ∉ closure A := fun h => hy ⟨h, hi⟩
        have hev : ∀ᶠ t in nhds t0, (t, y) ∉ A := by
          have := ((continuous_id.prodMk continuous_const).continuousAt (x := t0)).eventually
            (isClosed_closure.isOpen_compl.mem_nhds (show (t0, y) ∈ (closure A)ᶜ from hc))
          exact this.mono (fun t ht h => ht (subset_closure h))
        have h0 : ContinuousAt (fun _ : Space d => (0:ℝ)) t0 := continuousAt_const
        refine h0.congr ?_
        filter_upwards [hev] with t ht
        simp [Set.indicator, ht]
  have hqc : Continuous q := by
    have h1 := cont_int B hm hfr
    have h2 := cont_int Set.univ MeasurableSet.univ (fun t => by simp)
    have h3 : (fun t => marginal p t) = fun t => ∫ y, (Set.univ : Set (Space d × Space e)).indicator p (t, y) := by
      ext t; simp [marginal]
    have h2' : Continuous (marginal (d := d) (e := e) p) := by
      have : marginal (d := d) (e := e) p = fun t => ∫ y, (Set.univ : Set (Space d × Space e)).indicator p (t, y) := h3
      rw [this]; exact h2
    exact h1.div h2' (fun t => (hmg t).ne')
  have hq01 : ∀ t, q t ∈ Icc (0:ℝ) 1 := by
    intro t
    have hpt : Continuous (fun y : Space e => p (t, y)) := hp.comp (by fun_prop)
    have hint : Integrable (fun y : Space e => p (t, y)) volume :=
      hgi.mono' hpt.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_of_nonneg (hb t y).1]; exact (hb t y).2))
    have hind : ∀ y, B.indicator p (t, y) = Set.indicator {y | (t, y) ∈ B} (fun y => p (t, y)) y := by
      intro y; by_cases h : (t, y) ∈ B <;> simp [Set.indicator, h]
    have hmeas : MeasurableSet {y : Space e | (t, y) ∈ B} := measurable_prodMk_left hm
    have i0 : 0 ≤ ∫ y, B.indicator p (t, y) := integral_nonneg (fun y => by
      by_cases h : (t, y) ∈ B <;> simp [Set.indicator, h, (hb t y).1])
    have i1 : ∫ y, B.indicator p (t, y) ≤ marginal p t := by
      simp only [hind, marginal]
      rw [integral_indicator hmeas]
      exact setIntegral_le_integral hint (Filter.Eventually.of_forall (fun y => (hb t y).1))
    refine ⟨div_nonneg i0 (hmg t).le, ?_⟩
    rw [div_le_one (hmg t)]; exact i1
  refine ⟨q, hqc, hq01, ?_⟩
  intro S hS
  have hI : Integrable (B.indicator p) (volume.prod volume) := hpi.indicator hm
  have e1 : ∀ t, q t * marginal p t = ∫ y, (B.indicator p) (t, y) := by
    intro t; simp only [hq]; field_simp [(hmg t).ne']
  have e2 : (∫ t in S, q t * marginal p t) = ∫ t in S, ∫ y, (B.indicator p) (t, y) := by
    exact setIntegral_congr_fun hS (fun t _ => e1 t)
  rw [e2]
  have e3 : ∫ z in (S ×ˢ (univ : Set (Space e))) ∩ B, p z ∂(volume.prod volume)
      = ∫ z in S ×ˢ (univ : Set (Space e)), B.indicator p z ∂(volume.prod volume) := by
    exact (setIntegral_indicator hm).symm
  rw [e3, setIntegral_prod _ hI.integrableOn]
  simp
