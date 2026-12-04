import OMAStatements.S_mo_385660
open OMA.S_mo_385660
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology
namespace OUProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ≥0 → E →L[ℝ] E}

lemma slope_iff (x y : E) (r : ℝ) :
    HasDerivWithinAt (orbit T x) y (Ioi r) r ↔
      Tendsto (slope (orbit T x) r) (𝓝[Ioi r] r) (𝓝 y) := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi r \ {r} = Ioi r by
      ext t
      simp only [mem_diff, mem_Ioi, mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, ne_of_gt h⟩⟩]

lemma deriv_right (ha : ∀ s t x, T (s + t) x = T s (T t x))
    {x y : E} (h : (x,y) ∈ generatorGraph T) (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt (orbit T x) (orbit T y r) (Ioi r) r := by
  have hh : HasDerivWithinAt (fun t => T r.toNNReal (orbit T x t)) (T r.toNNReal y) (Ioi 0) 0 := by
    simpa using (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (T r.toNNReal)).clm_apply
      (show HasDerivWithinAt (orbit T x) y (Ioi 0) 0 from h)
  have ht : HasDerivWithinAt (fun t : ℝ => t - r) 1 (Ioi r) r :=
    (hasDerivAt_id r |>.sub_const r).hasDerivWithinAt
  have he : r - r = 0 := sub_self _
  have hh0 : HasDerivWithinAt (fun t => T r.toNNReal (orbit T x t))
      (T r.toNNReal y) (Ioi 0) ((fun t : ℝ => t-r) r) := by simpa using hh
  have hh' := hh0.scomp (h := fun t : ℝ => t-r) r ht
    (show MapsTo (fun t : ℝ => t-r) (Ioi r) (Ioi 0) from fun t ht => show 0 < t-r from sub_pos.mpr ht)
  simp only [one_smul] at hh'
  apply hh'.congr
  · intro t ht
    have htr : r ≤ t := le_of_lt ht
    change T t.toNNReal x = T r.toNNReal (T (t-r).toNNReal x)
    rw [← ha, ← Real.toNNReal_add hr (sub_nonneg.mpr htr)]
    congr 2
    ring
  · change T r.toNNReal x = T r.toNNReal (T (r-r).toNNReal x)
    rw [sub_self]
    have hz : (0 : ℝ).toNNReal = 0 := by simp
    rw [hz, ← ha, add_zero]

lemma avg (f : ℝ → E) (hf : Continuous f) :
    Tendsto (fun t : ℝ => t⁻¹ • (∫ s in (0 : ℝ)..t, f s)) (𝓝[Ioi 0] 0) (𝓝 (f 0)) := by
  have h := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (hf.intervalIntegrable 0 0) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt).hasDerivWithinAt (s := Ioi (0 : ℝ))
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp h)
  rw [show Ioi (0 : ℝ) \ {(0 : ℝ)} = Ioi 0 by ext t; simp] at hs
  change Tendsto (fun t => slope (fun u => ∫ s in (0 : ℝ)..u, f s) 0 t) _ _ at hs
  simpa only [slope_def_module, sub_zero, intervalIntegral.integral_same] using hs

lemma graph_iff (hz : ∀ x, T 0 x = x)
    (ha : ∀ s t x, T (s + t) x = T s (T t x))
    (hc : ∀ x, Continuous (orbit T x)) (x y : E) :
    (x,y) ∈ generatorGraph T ↔
      ∀ t > 0, (∫ s in (0 : ℝ)..t, orbit T y s) = orbit T x t - x := by
  have h0 : orbit T x 0 = x := by simpa [orbit] using hz x
  constructor
  · intro h t ht
    conv_rhs => rhs; rw [← h0]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc x).continuousOn
      _ ((hc y).intervalIntegrable _ _)
    intro r hr
    rw [min_eq_left ht.le] at hr
    exact deriv_right ha h r hr.1.le
  · intro h
    change HasDerivWithinAt _ _ _ _
    apply (slope_iff x y 0).mpr
    have hlim := avg (orbit T y) (hc y)
    rw [show orbit T y 0 = y by simp [orbit, hz]] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t⁻¹ • (∫ s in (0 : ℝ)..t, orbit T y s) = slope (orbit T x) 0 t
    rw [slope_def_module, sub_zero, h0, h t ht]

lemma commute_graph (ha : ∀ s t x, T (s + t) x = T s (T t x)) {x y : E}
    (h : (x,y) ∈ generatorGraph T) (t : ℝ≥0) :
    (T t x,T t y) ∈ generatorGraph T := by
  have hh : HasDerivWithinAt (fun r => T t (orbit T x r)) (T t y) (Ioi 0) 0 := by
    simpa using (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (T t)).clm_apply
      (show HasDerivWithinAt (orbit T x) y (Ioi 0) 0 from h)
  have he (r : ℝ) : orbit T (T t x) r = T t (orbit T x r) := by
    simp only [orbit, ← ha, add_comm r.toNNReal t]
  exact hh.congr (fun r _ => he r) (he 0)

noncomputable def intOp (hc : ∀ x, Continuous (orbit T x))
    (hn : ∀ t, ‖T t‖ ≤ 1) (t : ℝ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ s in (0 : ℝ)..t, orbit T x s
      map_add' := fun x y => by
        simpa [orbit] using intervalIntegral.integral_add
          ((hc x).intervalIntegrable 0 t) ((hc y).intervalIntegrable 0 t)
      map_smul' := fun c x => by
        simpa [orbit] using intervalIntegral.integral_smul c (orbit T x) (a := 0) (b := t) }
    |t| (fun x => by
      simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (f := orbit T x) (C := ‖x‖)
        (fun s _ => by simpa [orbit] using (T s.toNNReal).le_of_opNorm_le (hn _) x))

lemma graph_closed (hz : ∀ x, T 0 x = x)
    (ha : ∀ s t x, T (s + t) x = T s (T t x))
    (hc : ∀ x, Continuous (orbit T x)) (hn : ∀ t, ‖T t‖ ≤ 1) :
    IsClosed (generatorGraph T) := by
  have he : generatorGraph T = ⋂ t : Ioi (0 : ℝ),
      {z : E × E | intOp hc hn t z.2 = T (t : ℝ).toNNReal z.1 - z.1} := by
    ext z
    obtain ⟨x,y⟩ := z
    simp only [mem_iInter, mem_setOf_eq, Subtype.forall]
    exact graph_iff hz ha hc x y
  rw [he]
  exact isClosed_iInter (fun t => isClosed_eq ((intOp hc hn t).continuous.comp continuous_snd)
    (((T (t : ℝ).toNNReal).continuous.comp continuous_fst).sub continuous_fst))

lemma integral_submodule {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {f : α → E}
    (hf : Integrable f μ) (hm : ∀ᵐ a ∂μ, f a ∈ S) : (∫ a, f a ∂μ) ∈ S := by
  letI : IsClosed (S : Set E) := hS
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL (∫ a, f a ∂μ) = 0
  rw [← S.mkQL.integral_comp_comm hf]
  apply integral_eq_zero_of_ae
  filter_upwards [hm] with a ha
  exact (Submodule.Quotient.mk_eq_zero S).mpr ha

end OUProof
namespace OUProof
open scoped Laplacian
variable {d : ℕ} {p : ℝ≥0∞}

lemma lap_sum (f : Space d → ℝ) (x : Space d) :
    Δ f x = ∑ i : Fin d, (iteratedFDeriv ℝ 2 f x) (fun _ => EuclideanSpace.basisFun (Fin d) ℝ i) := by
  change tensorIteratedFDerivTwo ℝ f x (InnerProductSpace.canonicalCovariantTensor _) = _
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum _ (EuclideanSpace.basisFun (Fin d) ℝ), map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo, iteratedFDeriv_two_apply]

lemma contDiff_two {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ((2 : ℕ) : ℕ∞ω) f :=
  hf.of_le (by exact WithTop.coe_le_coe.mpr (show ((2 : ℕ) : ℕ∞) ≤ ⊤ from le_top))

lemma continuous_diff {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (differential f) := by
  have h2 := hf.continuous_iteratedFDeriv (m := 2) (by exact WithTop.coe_le_coe.mpr (show ((2 : ℕ) : ℕ∞) ≤ ⊤ from le_top))
  simp only [show differential f = fun x => _ from funext (fun x => (congrArg (fun l => l - fderiv ℝ f x x) (lap_sum f x)))]
  exact (continuous_finset_sum _ (fun i _ =>
    (ContinuousMultilinearMap.apply ℝ _ _ (fun _ : Fin 2 => EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.comp h2)).sub
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_id)

lemma compact_diff {f : Space d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (differential f) := by
  have h₁ : HasCompactSupport (Laplacian.laplacian f) :=
    (hf.iteratedFDeriv (𝕜 := ℝ) 2).mono (by
      intro x hx
      simp only [Function.mem_support, lap_sum] at hx ⊢
      intro h
      simp [h] at hx)
  have h₂ : HasCompactSupport (fun x => fderiv ℝ f x x) :=
    (hf.fderiv ℝ).mono (by
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro h
      simp [h] at hx)
  exact h₁.sub h₂

lemma mem_test {f : Space d → ℝ} (hf : IsTest f) : MemLp f p (gamma d) := by
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact MemLp.of_bound hf.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

lemma mem_diff {f : Space d → ℝ} (hf : IsTest f) : MemLp (differential f) p (gamma d) := by
  obtain ⟨C,hC⟩ := (compact_diff hf.2).exists_bound_of_continuous (continuous_diff hf.1)
  exact MemLp.of_bound (continuous_diff hf.1).aestronglyMeasurable C (Eventually.of_forall hC)

lemma diff_add {f g : Space d → ℝ} (hf : IsTest f) (hg : IsTest g) :
    differential (f + g) = differential f + differential g := by
  ext x
  simp only [differential, lap_sum, iteratedFDeriv_add (contDiff_two hf.1) (contDiff_two hg.1),
    Pi.add_apply, ContinuousMultilinearMap.add_apply, Finset.sum_add_distrib,
    fderiv_add (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x),
    ContinuousLinearMap.add_apply]
  ring

lemma diff_smul {f : Space d → ℝ} (hf : IsTest f) (c : ℝ) :
    differential (c • f) = c • differential f := by
  ext x
  simp only [differential, lap_sum,
    fderiv_const_smul (hf.1.differentiable (by simp) x), ContinuousLinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : fderiv ℝ (c • f) = c • fderiv ℝ f := funext
    (fun z => fderiv_const_smul (hf.1.differentiable (by simp) z) c)
  have h2 : Differentiable ℝ (fderiv ℝ f) := by
    exact ((contDiff_two hf.1).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  simp only [iteratedFDeriv_two_apply, h1, fderiv_const_smul (h2 x),
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

noncomputable def testSub (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (GaussianLp d p × GaussianLp d p) where
  carrier := testGraph d p
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, Lp.coeFn_zero ℝ p (gamma d), ?_⟩
    have hh : differential (0 : Space d → ℝ) = 0 := by
      funext x
      simp [differential, lap_sum]
    rw [hh]
    exact Lp.coeFn_zero ℝ p (gamma d)
  add_mem' := by
    rintro a b ⟨f,hf,hfa,hfa'⟩ ⟨g,hg,hgb,hgb'⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.add hg.2⟩, ?_, ?_⟩
    · exact (Lp.coeFn_add a.1 b.1).trans (hfa.add hgb)
    · rw [diff_add hf hg]
      exact (Lp.coeFn_add a.2 b.2).trans (hfa'.add hgb')
  smul_mem' := by
    rintro c a ⟨f,hf,hfa,hfa'⟩
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.smul_left⟩, ?_, ?_⟩
    · exact (Lp.coeFn_smul c a.1).trans (hfa.const_smul c)
    · rw [diff_smul hf c]
      exact (Lp.coeFn_smul c a.2).trans (hfa'.const_smul c)

end OUProof
namespace OUProof
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma lp_bound {f : Space d → ℝ} (hf : MemLp f p (gamma d))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal hC
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := gamma d) (Eventually.of_forall h)

lemma lp_cont {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (hp : p ≠ ⊤) {F : Y → Space d → ℝ} {w : Space d → ℝ}
    (hw : MemLp w p (gamma d)) (hwm : Measurable w)
    (hF : ∀ y, Continuous (F y)) (hc : ∀ x, Continuous (fun y => F y x))
    (hb : ∀ y x, ‖F y x‖ ≤ w x) :
    Continuous (fun y => (hw.of_le (hF y).aestronglyMeasurable
      (Eventually.of_forall (fun x => (hb y x).trans (le_abs_self _)))).toLp (F y)) := by
  let m (y : Y) : MemLp (F y) p (gamma d) :=
    hw.of_le (hF y).aestronglyMeasurable
      (Eventually.of_forall (fun x => (hb y x).trans (le_abs_self _)))
  change Continuous (fun y => (m y).toLp (F y))
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto _ _ (𝓝 ((m y).toLp (F y)))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  have he (z : Y) : eLpNorm (↑↑((m z).toLp (F z)) - F y) p (gamma d) =
      eLpNorm (F z - F y) p (gamma d) :=
    eLpNorm_congr_ae ((m z).coeFn_toLp.sub EventuallyEq.rfl)
  simp only [he]
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hw2 := hw.const_smul (2 : ℝ)
  have hfin := hw2.eLpNorm_lt_top.ne
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hp] at hfin
  have hfin' : (∫⁻ x, ‖(2 : ℝ) • w x‖ₑ ^ p.toReal ∂gamma d) ≠ ⊤ := by
    intro hn
    exact hfin (by simpa only [Pi.smul_apply, hn] using ENNReal.top_rpow_of_pos (one_div_pos.mpr hr))
  have hl := tendsto_lintegral_filter_of_dominated_convergence
    (μ := gamma d) (l := 𝓝 y) (f := fun _ => 0)
    (F := fun z x => ‖F z x - F y x‖ₑ ^ p.toReal)
    (fun x => ‖(2 : ℝ) • w x‖ₑ ^ p.toReal)
    (Eventually.of_forall (fun z => (ENNReal.continuous_rpow_const.measurable.comp
      (((hF z).sub (hF y)).measurable.enorm))))
    (Eventually.of_forall (fun z => Eventually.of_forall (fun x => by
      apply ENNReal.rpow_le_rpow _ hr.le
      rw [← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hh := norm_sub_le (F z x) (F y x)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), two_mul]
      exact hh.trans (add_le_add ((hb z x).trans (le_abs_self _)) ((hb y x).trans (le_abs_self _))))))
    hfin' (Eventually.of_forall (fun x => by
      have hsub : Tendsto (fun z => F z x - F y x) (𝓝 y) (𝓝 (0 : ℝ)) := by
        simpa only [sub_self] using (((hc x).continuousAt (x := y)).tendsto.sub
          (tendsto_const_nhds (x := F y x)))
      have hh := (ENNReal.continuous_rpow_const (y := p.toReal).tendsto ‖(0 : ℝ)‖ₑ).comp hsub.enorm
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using hh))
  simp only [lintegral_zero] at hl
  have hh := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hl
  simpa only [eLpNorm_eq_lintegral_rpow_enorm hp0 hp, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr), Function.comp_def, Pi.sub_apply] using hh

end OUProof
namespace OUProof
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma test_dense (hp : p ≠ ⊤) (x : GaussianLp d p) :
    x ∈ closure (Prod.fst '' testGraph d p) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hgC,hgε,hg,hgM⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le hp
      (ε := ENNReal.ofReal (ε / 3)) (by simp [hε])
  obtain ⟨f,hfs,hfg,hfC⟩ := hg.exists_contDiff_approx ⊤
    (ε := fun _ => ε / 3) continuous_const (fun _ => by positivity)
  have hf : IsTest f := ⟨hfs,hgC.mono hfC⟩
  let y := (mem_test (p := p) hf).toLp f
  let z := hgM.toLp g
  have hxz : dist x z ≤ ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply le_trans _ hgε
    exact le_of_eq (eLpNorm_congr_ae ((Lp.coeFn_sub x z).trans (EventuallyEq.rfl.sub hgM.coeFn_toLp)))
  have hyz : dist y z ≤ ε / 3 := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    apply lp_bound _ (by positivity)
    intro a
    exact le_of_lt (by simpa [dist_eq_norm] using hfg a)
  refine ⟨y, ⟨(y,(mem_diff (p := p) hf).toLp _), ⟨f,hf,
    (mem_test hf).coeFn_toLp,(mem_diff hf).coeFn_toLp⟩, rfl⟩, ?_⟩
  have hh := dist_triangle x z y
  rw [dist_comm z y] at hh
  linarith

noncomputable def setInt (s : Set (Space d)) : GaussianLp d p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ a in s, x a ∂gamma d
      map_add' := fun x y => by
        rw [integral_congr_ae ((Lp.coeFn_add x y).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_add ((Lp.memLp x).integrable Fact.out).integrableOn
          ((Lp.memLp y).integrable Fact.out).integrableOn
      map_smul' := fun c x => by
        rw [integral_congr_ae ((Lp.coeFn_smul c x).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_smul c _ }
    1 (fun x => by
      rw [one_mul, Lp.norm_def]
      apply (norm_integral_le_integral_norm _).trans
      rw [integral_norm_eq_lintegral_enorm ((Lp.memLp x).integrable Fact.out).integrableOn.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm]
      apply ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_le_eLpNorm_of_exponent_le Fact.out (Lp.memLp x).1))

lemma average_first (T : ℝ≥0 → GaussianLp d p →L[ℝ] GaussianLp d p)
    (hT : IsOUSemigroup T) {f : Space d → ℝ} (hf : IsTest f)
    {u : GaussianLp d p} (hu : u =ᵐ[gamma d] f) (t : ℝ≥0)
    (K : Space d → GaussianLp d p × GaussianLp d p) (hK : Integrable K (gamma d))
    (hk : ∀ y, (K y).1 =ᵐ[gamma d] (fun x => f (Real.exp (-(t : ℝ)) • x +
      Real.sqrt (1 - Real.exp (-(t : ℝ)) ^ 2) • y))) :
    (∫ y, K y ∂gamma d).1 = T t u := by
  let F : Space d × Space d → ℝ := fun xy =>
    f (Real.exp (-(t : ℝ)) • xy.1 + Real.sqrt (1 - Real.exp (-(t : ℝ)) ^ 2) • xy.2)
  have hF : Continuous F :=
    hf.1.continuous.comp (show Continuous (fun xy : Space d × Space d =>
      Real.exp (-(t : ℝ)) • xy.1 + Real.sqrt (1 - Real.exp (-(t : ℝ)) ^ 2) • xy.2) by fun_prop)
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  apply Lp.ext
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((Lp.memLp _).integrable Fact.out).integrableOn)
    (fun s _ _ => ((Lp.memLp _).integrable Fact.out).integrableOn)
  intro s hs _
  let L : (GaussianLp d p × GaussianLp d p) →L[ℝ] ℝ :=
    (setInt s).comp (ContinuousLinearMap.fst ℝ _ _)
  change L (∫ y, K y ∂gamma d) = ∫ x in s, (T t u) x ∂gamma d
  rw [← L.integral_comp_comm hK]
  rw [setIntegral_congr_ae hs ((hT.mehler_apply t u f hf hu).mono (fun x hx _ => hx))]
  change (∫ y, L (K y) ∂gamma d) = ∫ x in s, (∫ y, F (x,y) ∂gamma d) ∂gamma d
  rw [integral_integral_swap (μ := (gamma d).restrict s) (ν := gamma d)
    (f := fun x y => F (x,y))
    (Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall (fun xy => hC _)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  exact setIntegral_congr_ae hs ((hk y).mono (fun x hx _ => hx))

end OUProof
namespace OUProof
open scoped Laplacian
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma affine_test {f : Space d → ℝ} (hf : IsTest f) {a : ℝ} (ha : a ≠ 0) (v : Space d) :
    IsTest (fun x => f (a • x + v)) := by
  refine ⟨hf.1.comp ((contDiff_id.const_smul a).add contDiff_const), ?_⟩
  exact hf.2.comp_homeomorph ((Homeomorph.smulOfNeZero a ha).trans (Homeomorph.addRight v))

lemma affine_iter {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (v x : Space d)
    (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => f (a • z + v)) x =
      a ^ n • iteratedFDeriv ℝ n f (a • x + v) := by
  have hn : ContDiff ℝ (n : ℕ∞ω) (fun z => f (z + v)) :=
    (hf.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).comp
      (contDiff_id.add contDiff_const)
  exact (congrFun (iteratedFDeriv_comp_const_smul a hn) x).trans
    (congrArg (fun z => a ^ n • z) (iteratedFDeriv_comp_add_right n v (a • x)))

lemma affine_diff {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (v x : Space d) :
    differential (fun z => f (a • z + v)) x =
      a ^ 2 * Δ f (a • x + v) - a * fderiv ℝ f (a • x + v) x := by
  simp only [differential, lap_sum, affine_iter hf, smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  have h := congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Space d) ℝ =>
    m (fun _ => x)) (affine_iter hf a v x 1)
  simpa only [iteratedFDeriv_one_apply, smul_apply, smul_eq_mul, pow_one] using h

lemma continuous_lap {f : Space d → ℝ} (hf : IsTest f) : Continuous (Δ f) := by
  have h := (continuous_diff hf.1).add ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_id)
  convert h using 1
  funext x
  simp [differential]

lemma compact_lap {f : Space d → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  apply (hf.iteratedFDeriv (𝕜 := ℝ) 2).mono
  intro x hx
  simp only [Function.mem_support, lap_sum] at hx ⊢
  intro h
  simp [h] at hx

lemma norm_toLp_le {f w : Space d → ℝ} (hf : MemLp f p (gamma d))
    (hw : MemLp w p (gamma d)) (h : ∀ x, ‖f x‖ ≤ ‖w x‖) :
    ‖hf.toLp f‖ ≤ ‖hw.toLp w‖ := by
  simp only [Lp.norm_toLp]
  exact ENNReal.toReal_mono hw.eLpNorm_lt_top.ne (eLpNorm_mono h)

lemma preserved_test {T : ℝ≥0 → GaussianLp d p →L[ℝ] GaussianLp d p}
    (hT : IsOUSemigroup T) (hp : p ≠ ⊤)
    (hclosed : IsClosed (generatorGraph T)) {u v : GaussianLp d p}
    (huv : (u,v) ∈ testGraph d p) (t : ℝ≥0) :
    (T t u,T t v) ∈ closure (testGraph d p) := by
  obtain ⟨f,hf,hu,hv⟩ := huv
  let a := Real.exp (-(t : ℝ))
  let b := Real.sqrt (1 - a ^ 2)
  let F (y x : Space d) := f (a • x + b • y)
  have ht (y : Space d) : IsTest (F y) := affine_test hf (Real.exp_ne_zero _) _
  let G (y : Space d) := differential (F y)
  have hG (y x : Space d) : G y x = a ^ 2 * Δ f (a • x + b • y) -
      a * fderiv ℝ f (a • x + b • y) x := affine_diff hf.1 _ _ _
  let K (y : Space d) : GaussianLp d p × GaussianLp d p :=
    ((mem_test (ht y)).toLp (F y), (mem_diff (ht y)).toLp (G y))
  have hk (y : Space d) : K y ∈ testGraph d p :=
    ⟨F y,ht y,(mem_test (ht y)).coeFn_toLp,(mem_diff (ht y)).coeFn_toLp⟩
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨D,hD⟩ := (compact_lap hf.2).exists_bound_of_continuous (continuous_lap hf)
  obtain ⟨J,hJ⟩ := (hf.2.fderiv ℝ).exists_bound_of_continuous (hf.1.continuous_fderiv (by simp))
  let w (x : Space d) := ‖a ^ 2‖ * D + ‖a‖ * J * ‖x‖
  have hwc : Continuous w := continuous_const.add (continuous_norm.const_mul _)
  have hw : MemLp w p (gamma d) :=
    (memLp_const (‖a ^ 2‖ * D)).add
      ((ProbabilityTheory.IsGaussian.memLp_id (gamma d) p hp).norm.const_smul (‖a‖ * J))
  have hb (y x : Space d) : ‖G y x‖ ≤ w x := by
    rw [hG]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ f (a • x + b • y)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hJ _) (norm_nonneg _))) (norm_nonneg _)
  have hKc : Continuous K := by
    apply Continuous.prodMk
    · exact lp_cont hp (memLp_const C) measurable_const (fun y => (ht y).1.continuous)
        (fun x => hf.1.continuous.comp (continuous_const.add (continuous_id.const_smul b))) (fun _ _ => hC _)
    · apply lp_cont hp hw hwc.measurable (fun y => continuous_diff (ht y).1) _ hb
      intro x
      change Continuous (fun y => G y x)
      simp only [hG]
      have hxy : Continuous (fun y : Space d => a • x + b • y) :=
        continuous_const.add (continuous_id.const_smul b)
      exact ((continuous_lap hf).comp hxy |>.const_mul _).sub
        ((((hf.1.continuous_fderiv (by simp)).comp hxy).clm_apply continuous_const).const_mul _)
  have hKi : Integrable K (gamma d) := by
    refine Integrable.of_bound hKc.aestronglyMeasurable (max C ‖hw.toLp w‖) (Eventually.of_forall fun y => ?_)
    change max ‖(K y).1‖ ‖(K y).2‖ ≤ _
    exact max_le
      ((lp_bound (mem_test (ht y)) ((norm_nonneg (f 0)).trans (hC 0)) (fun _ => hC _)).trans (le_max_left _ _))
      ((norm_toLp_le (mem_diff (ht y)) hw (fun x => (hb y x).trans (le_abs_self _))).trans (le_max_right _ _))
  let S := (testSub d p).topologicalClosure
  have hc : (∫ y, K y ∂gamma d) ∈ closure (testGraph d p) :=
    S.convex.integral_mem (Submodule.isClosed_topologicalClosure _) (Eventually.of_forall fun y =>
      subset_closure (hk y)) hKi
  have hc' := closure_minimal hT.extends_test hclosed hc
  have he := average_first T hT hf hu t K hKi (fun y => (mem_test (ht y)).coeFn_toLp)
  have hgen : (T t u,T t v) ∈ generatorGraph T :=
    commute_graph hT.add_apply (hT.extends_test ⟨f,hf,hu,hv⟩) t
  have he' : (∫ y, K y ∂gamma d).2 = T t v := by
    have h₁ := (show HasDerivWithinAt (orbit T (∫ y, K y ∂gamma d).1)
        (∫ y, K y ∂gamma d).2 (Ioi 0) 0 from hc').derivWithin (uniqueDiffWithinAt_Ioi 0)
    rw [he] at h₁
    exact h₁.symm.trans ((show HasDerivWithinAt _ _ _ _ from hgen).derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hh : (∫ y, K y ∂gamma d) = (T t u,T t v) := Prod.ext he he'
  rwa [hh] at hc

end OUProof
open OUProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_385660.main := by
  intro d p hp hpfin
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  intro T hT
  let E := GaussianLp d p
  let S := (testSub d p).topologicalClosure
  have hS : IsClosed (S : Set (E × E)) := Submodule.isClosed_topologicalClosure _
  have hclosed := graph_closed hT.zero_apply hT.add_apply hT.continuous_orbit hT.norm_le
  apply Subset.antisymm _ (closure_minimal hT.extends_test hclosed)
  rintro ⟨x,y⟩ hxy
  change (x,y) ∈ S
  let A (t : ℝ) : E →L[ℝ] E := intOp hT.continuous_orbit hT.norm_le t
  let M (t : ℝ) : E →L[ℝ] E × E :=
    (A t).prod (T t.toNNReal - ContinuousLinearMap.id ℝ E)
  have he (u v : E) (h : (u,v) ∈ generatorGraph T) (t : ℝ) (ht : 0 < t) :
      M t u = (A t u,A t v) :=
    Prod.ext rfl (((graph_iff hT.zero_apply hT.add_apply hT.continuous_orbit u v).mp h t ht).symm)
  have hm (t : ℝ) (ht : 0 < t) (u : E) : M t u ∈ S := by
    have hc : IsClosed {u : E | M t u ∈ S} := hS.preimage (M t).continuous
    apply closure_minimal _ hc (test_dense hpfin u)
    rintro _ ⟨⟨u,v⟩, huv, rfl⟩
    change M t u ∈ S
    rw [he u v (hT.extends_test huv) t ht]
    let F (s : ℝ) : E × E := (orbit T u s,orbit T v s)
    have hF : Continuous F :=
      (hT.continuous_orbit u).prodMk (hT.continuous_orbit v)
    have hi := hF.intervalIntegrable (μ := volume) 0 t
    have hh : (∫ s in (0 : ℝ)..t, F s) ∈ S := by
      rw [intervalIntegral.integral_of_le ht.le]
      apply integral_submodule S hS (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le |>.mp hi)
      exact Eventually.of_forall (fun s => preserved_test hT hpfin hclosed huv s.toNNReal)
    have hp₁ := (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hi
    have hp₂ := (ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hi
    have hp' : (A t u,A t v) = ∫ s in (0 : ℝ)..t, F s := Prod.ext hp₁ hp₂
    exact hp' ▸ hh
  have hu := avg (orbit T x) (hT.continuous_orbit x)
  have hv := avg (orbit T y) (hT.continuous_orbit y)
  have hz (u : E) : orbit T u 0 = u := by simp [orbit, hT.zero_apply]
  rw [hz] at hu hv
  have hl : Tendsto (fun t : ℝ => t⁻¹ • (A t x,A t y)) (𝓝[Ioi 0] 0) (𝓝 (x,y)) :=
    hu.prodMk_nhds hv
  apply hS.mem_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← he x y hxy t ht]
  exact S.smul_mem _ (hm t ht x)
