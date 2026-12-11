import OMAStatements.S_mo_121786
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace OMA.LpDualAux

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def ind (p : ℝ≥0∞) (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} (hs : MeasurableSet s) (c : ℝ) : Lp ℝ p μ :=
  indicatorConstLp p hs (measure_ne_top μ s) c

open Classical in
private def signed (hp : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ) : SignedMeasure α where
  measureOf' s := if hs : MeasurableSet s then F (ind p μ hs 1) else 0
  empty' := by simp [ind, indicatorConstLp_empty]
  not_measurable' s hs := dif_neg hs
  m_iUnion' s hs hd := by
    classical
    simp only [dif_pos (MeasurableSet.iUnion hs), dif_pos (hs _)]
    let t (a : Finset ℕ) := ⋃ i ∈ (a : Set ℕ), s i
    have ht (a : Finset ℕ) : MeasurableSet (t a) :=
      a.finite_toSet.measurableSet_biUnion (fun i _ => hs i)
    have hsub (a : Finset ℕ) : t a ⊆ ⋃ i, s i := by
      exact iUnion₂_subset fun i _ => subset_iUnion s i
    have hmono : Monotone t := by
      intro a b hab x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, hab hi, hxi⟩
    have hempty : (⋂ a, (⋃ i, s i) \ t a) = (∅ : Set α) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((mem_iInter.mp hx ∅).1)
      exact (mem_iInter.mp hx {i}).2 (mem_iUnion₂.mpr ⟨i, by simp, hi⟩)
    have hm : Tendsto (fun a => μ (symmDiff (t a) (⋃ i, s i))) atTop (𝓝 0) := by
      have hh := tendsto_measure_iInter_atTop (μ := μ)
        (fun a => ((MeasurableSet.iUnion hs).diff (ht a)).nullMeasurableSet)
        (fun _ _ h => sdiff_subset_sdiff_right (hmono h)) ⟨∅, measure_ne_top μ _⟩
      rw [hempty, measure_empty] at hh
      simpa only [symmDiff_of_le (hsub _), Function.comp_def] using hh
    have hsum (a : Finset ℕ) : (∑ i ∈ a, F (ind p μ (hs i) 1)) = F (ind p μ (ht a) 1) := by
      induction a using Finset.induction_on with
      | empty =>
          have he : t ∅ = ∅ := by simp [t]
          simp [ind, he, indicatorConstLp_empty]
      | insert i a hi ih =>
          have he : t (insert i a) = s i ∪ t a := by
            simp [t]
          have hdis : Disjoint (s i) (t a) := by
            simp only [t, disjoint_iUnion_right]
            exact fun j hj => hd (ne_of_mem_of_not_mem hj hi).symm
          rw [Finset.sum_insert hi, ih]
          have he' : ind p μ (ht (insert i a)) 1 =
              ind p μ (hs i) 1 + ind p μ (ht a) 1 := by
            simp only [ind, he]
            exact indicatorConstLp_disjoint_union (hs i) (ht a) _ _ hdis 1
          rw [he', map_add]
    change Tendsto (fun a : Finset ℕ => ∑ i ∈ a, F (ind p μ (hs i) 1)) atTop _
    simp only [hsum]
    exact (F.continuous.tendsto _).comp
      (tendsto_indicatorConstLp_set (hs := MeasurableSet.iUnion hs) (ht := ht) hp hm)

private theorem density_ind (hp : p ≠ 0) (hpt : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ (s : Set α) (hs : MeasurableSet s), F (ind p μ hs 1) = ∫ x in s, g x ∂μ := by
  classical
  let ν := signed hpt F
  have ha : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s h
    by_cases hs : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at h
      have hz : ind p μ hs 1 = 0 := by
        apply norm_eq_zero.mp
        rw [ind, norm_indicatorConstLp hp hpt, Measure.real, h, ENNReal.toReal_zero,
          Real.zero_rpow (ne_of_gt (one_div_pos.mpr (ENNReal.toReal_pos hp hpt))), mul_zero]
      change (if h : MeasurableSet s then F (ind p μ h 1) else 0) = 0
      rw [dif_pos hs, hz, map_zero]
    · exact ν.not_measurable hs
  let g := ν.rnDeriv μ
  have hg := ν.integrable_rnDeriv μ
  refine ⟨g, ν.measurable_rnDeriv μ, hg, fun s hs => ?_⟩
  have h := congrArg (fun m : SignedMeasure α => m s) (ν.withDensityᵥ_rnDeriv_eq μ ha)
  rw [withDensityᵥ_apply hg hs] at h
  change _ = (if h : MeasurableSet s then F (ind p μ h 1) else 0) at h
  simpa only [dif_pos hs] using h.symm

private theorem bounded_integral (hpt : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ)
    {g : α → ℝ} (hgm : Measurable g) (hg : Integrable g μ)
    (hind : ∀ (s : Set α) (hs : MeasurableSet s), F (ind p μ hs 1) = ∫ x in s, g x ∂μ)
    {f : α → ℝ} (hfm : Measurable f) (hf : MemLp f p μ)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    F (hf.toLp f) = ∫ x, f x * g x ∂μ := by
  classical
  have hsint (a : SimpleFunc α ℝ) : Integrable (fun x => a x * g x) μ := by
    obtain ⟨K, hK⟩ := a.exists_forall_norm_le
    exact hg.bdd_mul a.measurable.aestronglyMeasurable (ae_of_all _ hK)
  have heq (a : SimpleFunc α ℝ) (ha : MemLp a p μ) :
      F (ha.toLp a) = ∫ x, a x * g x ∂μ := by
    induction a using SimpleFunc.induction with
    | @const c s hs =>
        have hI : ha.toLp _ = c • ind p μ hs 1 := by
          apply Lp.ext
          filter_upwards [ha.coeFn_toLp, Lp.coeFn_smul c (ind p μ hs 1),
            indicatorConstLp_coeFn (p := p) (μ := μ) (hs := hs)
              (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx hy hz
          change (c • ind p μ hs 1) x = c * ind p μ hs 1 x at hy
          change ind p μ hs 1 x = _ at hz
          rw [hx, hy, hz]
          by_cases h : x ∈ s <;> simp [SimpleFunc.coe_piecewise, h]
        rw [hI, map_smul, hind s hs]
        change c * (∫ x in s, g x ∂μ) = _
        rw [← integral_const_mul, ← integral_indicator hs]
        congr 1
        funext x
        by_cases h : x ∈ s <;> simp [SimpleFunc.coe_piecewise, h]
    | @add a b _ iha ihb =>
        obtain ⟨Ka, hKa⟩ := a.exists_forall_norm_le
        obtain ⟨Kb, hKb⟩ := b.exists_forall_norm_le
        have ha' : MemLp a p μ := MemLp.of_bound a.measurable.aestronglyMeasurable Ka (ae_of_all _ hKa)
        have hb' : MemLp b p μ := MemLp.of_bound b.measurable.aestronglyMeasurable Kb (ae_of_all _ hKb)
        have hLp : ha.toLp (↑(a + b)) = ha'.toLp a + hb'.toLp b := by
          rw [← MemLp.toLp_add ha' hb']
          exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (SimpleFunc.coe_add a b))
        rw [hLp, map_add, iha ha', ihb hb', ← integral_add (hsint a) (hsint b)]
        simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
  let S := range f ∪ {0}
  have hS : (0 : ℝ) ∈ S := by simp [S]
  let a := SimpleFunc.approxOn f hfm S 0 hS
  have ha (n : ℕ) : MemLp (a n) p μ := SimpleFunc.memLp_approxOn_range hfm hf n
  have hleft : Tendsto (fun n => F ((ha n).toLp (a n))) atTop (𝓝 (F (hf.toLp f))) :=
    (F.continuous.tendsto _).comp (SimpleFunc.tendsto_approxOn_range_Lp hpt hfm hf)
  have hright : Tendsto (fun n => ∫ x, a n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (C + C) * ‖g x‖)
    · exact fun n => ((a n).measurable.mul hgm).aestronglyMeasurable
    · exact hg.norm.const_mul _
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((SimpleFunc.norm_approxOn_zero_le hfm hS x n).trans (add_le_add (hb x) (hb x)))
        (norm_nonneg _)
    · refine ae_of_all _ fun x => ?_
      exact (SimpleFunc.tendsto_approxOn hfm hS
        (subset_closure (Or.inl (mem_range_self x)))).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft (by simpa only [heq] using hright)

private theorem density_memLp (hp : 1 < p) (hpt : p ≠ ∞)
    (F : Lp ℝ p μ →L[ℝ] ℝ) {g : α → ℝ} (hgm : Measurable g)
    (hF : ∀ (f : α → ℝ) (_hfm : Measurable f) (hf : MemLp f p μ),
      (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → F (hf.toLp f) = ∫ x, f x * g x ∂μ) :
    MemLp g p.conjExponent μ := by
  let q := p.conjExponent
  let P := p.toReal
  let Q := q.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hP : 1 < P := by simpa [P] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp
  let : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hPQ : P.HolderConjugate Q := ENNReal.HolderConjugate.toReal hP
  have hQ : 1 < Q := hPQ.symm.lt
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hqt : q ≠ ∞ := by
    intro ht
    have hz : Q = 0 := by simp [Q, ht]
    linarith
  have hprod : (Q - 1) * P = Q := by
    rw [hPQ.symm.conjugate_eq, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hQ.ne')]
  have hsum : Q⁻¹ + P⁻¹ = 1 := hPQ.symm.inv_add_inv_eq_one
  have hPm : 0 < P := zero_lt_one.trans hP
  have hQm : 0 < Q := zero_lt_one.trans hQ
  let A (n : ℕ) := {x | ‖g x‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hgm.norm measurable_const
  have hcover : AECover μ atTop A := by
    refine ⟨ae_of_all _ fun x => ?_, hA⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g x‖
    exact eventually_atTop.2 ⟨n, fun m hm => hn.trans (Nat.cast_le.mpr hm)⟩
  let k (x : α) := ‖g x‖ ^ Q
  have hkm : Measurable k := hgm.norm.pow_const _
  have hkn (x : α) : 0 ≤ k x := Real.rpow_nonneg (norm_nonneg _) _
  have hkint (n : ℕ) : IntegrableOn k (A n) μ := by
    have ha : ∀ᵐ x ∂μ.restrict (A n), x ∈ A n := ae_restrict_mem (hA n)
    exact (MemLp.of_bound hkm.aestronglyMeasurable ((n : ℝ) ^ Q)
      (ha.mono fun x hx => by
        rw [Real.norm_of_nonneg (hkn x)]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hQm.le) : MemLp k 1 _).integrable le_rfl
  apply (integrable_norm_rpow_iff hgm.aestronglyMeasurable hq0 hqt).1
  apply hcover.integrable_of_integral_norm_bounded (‖F‖ ^ Q) hkint
  refine Eventually.of_forall fun n => ?_
  let b (x : α) := ‖g x‖ ^ (Q - 1)
  have hbm : Measurable b := hgm.norm.pow_const _
  have hbn (x : α) : 0 ≤ b x := Real.rpow_nonneg (norm_nonneg _) _
  let f := (A n).indicator (fun x => if 0 ≤ g x then b x else -b x)
  have hfm : Measurable f :=
    (hbm.ite (measurableSet_le measurable_const hgm) hbm.neg).indicator (hA n)
  have hnorm (x : α) : ‖f x‖ = (A n).indicator b x := by
    by_cases hx : x ∈ A n <;> simp [f, hx, apply_ite, Real.norm_of_nonneg (hbn x)]
  have hb (x : α) : ‖f x‖ ≤ (n : ℝ) ^ (Q - 1) := by
    rw [hnorm]
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) hx hPQ.symm.sub_one_pos.le
    · rw [indicator_of_notMem hx]
      positivity
  have hf : MemLp f p μ := MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hfp (x : α) : ‖f x‖ ^ P = (A n).indicator k x := by
    rw [hnorm]
    by_cases hx : x ∈ A n
    · simp only [indicator_of_mem hx, b, k]
      rw [← Real.rpow_mul (norm_nonneg _), hprod]
    · simp [hx, Real.zero_rpow hPm.ne']
  have hfg (x : α) : f x * g x = (A n).indicator k x := by
    by_cases hx : x ∈ A n
    · have hsign : (if 0 ≤ g x then b x else -b x) * g x = b x * ‖g x‖ := by
        by_cases hgx : 0 ≤ g x
        · simp [hgx, Real.norm_of_nonneg hgx]
        · simp [hgx, Real.norm_of_nonpos (le_of_not_ge hgx), neg_mul, mul_neg]
      simp only [f, indicator_of_mem hx, hsign, b, k]
      calc
        _ = ‖g x‖ ^ (Q - 1) * ‖g x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add' (norm_nonneg _) (by linarith : Q - 1 + 1 ≠ 0), sub_add_cancel]
    · simp [f, hx]
  let I := ∫ x in A n, k x ∂μ
  have hI : 0 ≤ I := integral_nonneg hkn
  have hFn : F (hf.toLp f) = I := by
    rw [hF f hfm hf ⟨_, hb⟩]
    simp only [hfg, integral_indicator (hA n)]
    rfl
  have hLp : ‖hf.toLp f‖ = I ^ P⁻¹ := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm hp0 hpt,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)]
    change (∫ x, ‖f x‖ ^ P ∂μ) ^ P⁻¹ = I ^ P⁻¹
    simp only [hfp, integral_indicator (hA n), I]
  have hbound : I ≤ ‖F‖ * I ^ P⁻¹ := by
    calc
      I = ‖F (hf.toLp f)‖ := by rw [hFn, Real.norm_of_nonneg hI]
      _ ≤ ‖F‖ * ‖hf.toLp f‖ := F.le_opNorm _
      _ = _ := by rw [hLp]
  change (∫ x in A n, ‖k x‖ ∂μ) ≤ _
  simp only [Real.norm_of_nonneg (hkn _)]
  change I ≤ _
  rcases hI.eq_or_lt with hz | hi
  · rw [← hz]
    positivity
  have hfactor : I ^ Q⁻¹ * I ^ P⁻¹ = I := by
    rw [← Real.rpow_add hi, hsum, Real.rpow_one]
  have hcancel := le_of_mul_le_mul_right (hfactor.trans_le hbound) (Real.rpow_pos_of_pos hi P⁻¹)
  calc
    I = (I ^ Q⁻¹) ^ Q := by
      rw [← Real.rpow_mul hI, inv_mul_cancel₀ hQm.ne', Real.rpow_one]
    _ ≤ ‖F‖ ^ Q := Real.rpow_le_rpow (Real.rpow_nonneg hI _) hcancel hQm.le

private theorem lp_dual (hp : 1 < p) (hpt : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ v : Lp ℝ p.conjExponent μ, ∀ u : Lp ℝ p μ,
      F u = ∫ x, v x * u x ∂μ := by
  obtain ⟨g, hgm, hg, hind⟩ := density_ind (zero_lt_one.trans hp).ne' hpt F
  have hF (f : α → ℝ) (hfm : Measurable f) (hf : MemLp f p μ)
      (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) : F (hf.toLp f) = ∫ x, f x * g x ∂μ := by
    obtain ⟨C, hC⟩ := hb
    exact bounded_integral hpt F hgm hg hind hfm hf hC
  have hgq := density_memLp hp hpt F hgm hF
  let q := p.conjExponent
  let v : Lp ℝ q μ := hgq.toLp g
  let : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let G := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p v
  have hG (u : Lp ℝ p μ) : G u = ∫ x, v x * u x ∂μ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral v u
  refine ⟨v, fun u => (show F u = G u from ?_).trans (hG u)⟩
  refine Lp.induction hpt (fun w => F w = G w) ?_ ?_ (isClosed_eq F.continuous G.continuous) u
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    let f := s.indicator (fun _ => c)
    have hf : MemLp f p μ := memLp_indicator_const p hs c (Or.inr hμs.ne)
    have hb (x : α) : ‖f x‖ ≤ ‖c‖ := by
      by_cases hx : x ∈ s <;> simp [f, hx]
    change F (hf.toLp f) = G (hf.toLp f)
    rw [hF f (measurable_const.indicator hs) hf ⟨_, hb⟩, hG]
    apply integral_congr_ae
    filter_upwards [hgq.coeFn_toLp, hf.coeFn_toLp] with x hx hy
    change v x = g x at hx
    rw [hx, hy, mul_comm]
  · intro f g hf hg _ he hf'
    rw [map_add, map_add, he, hf']

open OMA.S_mo_121786

private theorem ambient_dual {N : ℕ} {Ω : Set (Space N)}
    [IsFiniteMeasure (domainMeasure Ω)] (hp : 1 < p) (hpt : p ≠ ∞)
    (F : Ambient Ω p →L[ℝ] ℝ) :
    ∃ f₀ : Lp ℝ p.conjExponent (domainMeasure Ω),
    ∃ f₁ : Lp ℝ p.conjExponent (pairMeasure Ω),
    ∀ u : Ambient Ω p, F u =
      (∫ x, f₀ x * u.1 x ∂domainMeasure Ω) +
      (∫ z, f₁ z * u.2 z ∂pairMeasure Ω) := by
  let E := Lp ℝ p (domainMeasure Ω)
  let H := Lp ℝ p (pairMeasure Ω)
  obtain ⟨f₀, h₀⟩ := lp_dual hp hpt (F.comp (ContinuousLinearMap.inl ℝ E H))
  obtain ⟨f₁, h₁⟩ := lp_dual hp hpt (F.comp (ContinuousLinearMap.inr ℝ E H))
  refine ⟨f₀, f₁, fun u => ?_⟩
  rw [← h₀ u.1, ← h₁ u.2]
  change F u = F (u.1, 0) + F (0, u.2)
  rcases u with ⟨u₁, u₂⟩
  rw [← map_add]
  simp

end OMA.LpDualAux

open OMA.S_mo_121786

theorem OMA.solution : type_of% @OMA.S_mo_121786.main := by
  intro N _ Ω _ hΩ _ s _ _ p hp hpt
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : IsFiniteMeasure (domainMeasure Ω) :=
    isFiniteMeasure_restrict.2 (hΩ.measure_lt_top (μ := volume)).ne
  constructor
  · intro F
    obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (sobolev Ω s p) F
    obtain ⟨f₀, f₁, h⟩ := OMA.LpDualAux.ambient_dual hp hpt.ne G
    exact ⟨f₀, f₁, fun u => (hG u).symm.trans (h u.val)⟩
  · intro F
    obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (sobolevZero Ω s p) F
    obtain ⟨H, hH, _⟩ := exists_extension_norm_eq (sobolev Ω s p) G
    obtain ⟨f₀, f₁, h⟩ := OMA.LpDualAux.ambient_dual hp hpt.ne H
    exact ⟨f₀, f₁, fun u => (hG u).symm.trans ((hH u.val).symm.trans (h u.val.val))⟩
