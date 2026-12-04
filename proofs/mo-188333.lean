import OMAStatements.S_mo_188333

open OMA.S_mo_188333
open MeasureTheory Set

def mo188333Hat (s : ℝ) : ℝ := max (1 - |s|) 0

lemma mo188333Hat_cont : Continuous mo188333Hat := by
  unfold mo188333Hat
  fun_prop

lemma mo188333Hat_zero {s : ℝ} (hs : s ∉ Icc (-1 : ℝ) 1) :
    mo188333Hat s = 0 := by
  have ha : ¬ |s| ≤ 1 := fun h => hs (abs_le.mp h)
  exact max_eq_right (by linarith [lt_of_not_ge ha])

def mo188333Fun (z : ℝ × ℝ) : ℝ :=
  mo188333Hat z.1 * (z.2 * mo188333Hat z.2)

lemma mo188333Fun_cont : Continuous mo188333Fun := by
  unfold mo188333Fun
  exact (mo188333Hat_cont.comp continuous_fst).mul
    (continuous_snd.mul (mo188333Hat_cont.comp continuous_snd))

lemma mo188333Fun_compact : HasCompactSupport mo188333Fun := by
  unfold HasCompactSupport
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  change mo188333Fun z ≠ 0 at hz
  change z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ Icc (-1 : ℝ) 1
  constructor
  · by_contra h
    exact hz (by simp [mo188333Fun, mo188333Hat_zero h])
  · by_contra h
    exact hz (by simp [mo188333Fun, mo188333Hat_zero h])

lemma mo188333Slice_compact (t : ℝ) : HasCompactSupport (fun s : ℝ => mo188333Fun (t,s)) := by
  unfold HasCompactSupport
  apply (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro s hs
  change mo188333Fun (t,s) ≠ 0 at hs
  by_contra h
  exact hs (by simp [mo188333Fun, mo188333Hat_zero h])

lemma mo188333Slice_odd (t s : ℝ) :
    mo188333Fun (t,-s) = -mo188333Fun (t,s) := by
  simp [mo188333Fun, mo188333Hat]

theorem OMA.solution : type_of% @OMA.S_mo_188333.main := by
  constructor
  · intro n μ hprob hloc p q hp hpc hq hqc heq
    have le_of_integrals :
        ∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ),
          Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
          (∀ t, (∫ y, f y ∂μ t) = ∫ y, g y ∂μ t) → ∀ x, f x ≤ g x := by
      intro f g hf hfc hg hgc hfg x
      by_contra h
      have hlt : g x < f x := lt_of_not_ge h
      let c : ℝ := (f x - g x) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hopen : IsOpen {y | c < f y - g y} :=
        isOpen_lt continuous_const (hf.sub hg)
      have hx : x ∈ {y | c < f y - g y} := by
        change c < f x - g x
        dsimp [c]
        linarith
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      obtain ⟨t, ht⟩ := hloc x r hr
      let : IsProbabilityMeasure (μ t) := hprob t
      have hfint : Integrable f (μ t) := hf.integrable_of_hasCompactSupport hfc
      have hgint : Integrable g (μ t) := hg.integrable_of_hasCompactSupport hgc
      have hle : (fun _ : EuclideanSpace ℝ (Fin n) => c) ≤ᵐ[μ t] (fun y => f y - g y) := by
        filter_upwards [ht] with y hy
        exact le_of_lt (hball (Metric.mem_ball.mpr hy))
      have hi := integral_mono_ae (integrable_const c) (hfint.sub hgint) hle
      simp [integral_sub hfint hgint, hfg t, hc.not_ge] at hi
    funext x
    exact le_antisymm (le_of_integrals p q hp hpc hq hqc heq x)
      (le_of_integrals q p hq hqc hp hpc (fun t => (heq t).symm) x)
  · refine ⟨mo188333Fun, mo188333Fun_cont, mo188333Fun_compact, ?_, ?_⟩
    · intro h
      have hh := congrFun h ((0 : ℝ), (1 / 2 : ℝ))
      norm_num [mo188333Fun, mo188333Hat, max_def] at hh
    · intro t
      have hs : Continuous (fun s : ℝ => mo188333Fun (t,s)) :=
        mo188333Fun_cont.comp (continuous_const.prodMk continuous_id)
      refine ⟨hs.integrable_of_hasCompactSupport (mo188333Slice_compact t), ?_⟩
      have hn : (∫ s : ℝ, mo188333Fun (t,-s)) = ∫ s : ℝ, mo188333Fun (t,s) := by
        have hm : MeasurePreserving (fun s : ℝ => -s) volume volume :=
          Measure.measurePreserving_neg volume
        exact hm.integral_comp (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
          (fun s : ℝ => mo188333Fun (t,s))
      rw [show (fun s : ℝ => mo188333Fun (t,-s)) = fun s : ℝ => -mo188333Fun (t,s) from
        funext (mo188333Slice_odd t), integral_neg] at hn
      linarith
