import OMAStatements.S_mo_282719

open MeasureTheory Filter Topology

namespace OMA.Mo282719Helper

open OMA.S_mo_282719

private noncomputable def cut (a : ℝ) (x : X) : ℂ :=
  if x.2 ≠ 0 ∧ x.1.1 / x.2 < a then 1 else 0

private def shift (a : ℝ) : G :=
  ⟨(((1, 0), (0, 1)), (a, 0)), by norm_num⟩

private lemma cut_comp_shift (a : ℝ) : cut 0 ∘ act (shift a) = cut (-a) := by
  funext x
  by_cases hz : x.2 = 0
  · simp [cut, act, hz]
  have hdiv : (x.1.1 + a * x.2) / x.2 = x.1.1 / x.2 + a :=
    (div_add' _ _ _ hz).symm
  have hlt : x.1.1 / x.2 + a < 0 ↔ x.1.1 / x.2 < -a := by
    constructor <;> intro h <;> linarith
  simp [cut, act, shift, hz, hdiv, hlt]

private lemma measurable_cut (a : ℝ) : Measurable (cut a) := by
  have hz : Measurable (fun x : X => x.2) := measurable_snd
  have hx : Measurable (fun x : X => x.1.1 / x.2) :=
    (measurable_fst.comp measurable_fst).div hz
  have hz0 : MeasurableSet {x : X | x.2 ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage hz
  exact Measurable.ite (hz0.inter (measurableSet_lt hx measurable_const))
    measurable_const measurable_const

private lemma proj_cut (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) :
    ProjectiveL2 μ (cut a) := by
  refine ⟨?_, MemLp.of_bound (measurable_cut a).aestronglyMeasurable 1 ?_⟩
  · intro r hr x
    simp [cut, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hr, mul_div_mul_left _ _ hr]
  · exact Eventually.of_forall fun x => by
      unfold cut
      split <;> simp

private lemma fixed_action {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : G → V →L[ℂ] V} (hA : Irred A) {v : V} (hv : v ≠ 0)
    (hfix : ∀ g, A g v = v) (g : G) (w : V) : A g w = w := by
  let W : Submodule ℂ V := Submodule.span ℂ {v}
  have hvW : v ∈ W := Submodule.mem_span_singleton_self v
  have hinv : ∀ g, ∀ w ∈ W, A g w ∈ W := by
    intro g u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hfix g]
    exact W.smul_mem c hvW
  have htop : W = ⊤ := (hA.2 W W.closed_of_finiteDimensional hinv).resolve_left (by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv hvW)
  have hw : w ∈ W := htop.symm ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, hfix g]

private lemma integral_sq_to_zero (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℕ → X → ℂ) (hm : ∀ n, Measurable (F n))
    (hb : ∀ n x, ‖F n x‖ ^ 2 ≤ 1)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖F n x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun n => ((hm n).norm.pow_const 2).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun x => by
      change |‖F n x‖ ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg ‖F n x‖)]
      exact hb n x)
    (by
      filter_upwards [hz] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [hn])
  simpa using h

end OMA.Mo282719Helper

open OMA.S_mo_282719 OMA.Mo282719Helper in
theorem OMA.solution : type_of% @OMA.S_mo_282719.main := by
  intro μ hfin hμ hz I _ ν V _ _ A T C hIrred hBound hSub hAct
  have hone : ProjectiveL2 μ 1 := ⟨fun _ _ _ => rfl, memLp_const 1⟩
  have hzero : ProjectiveL2 μ 0 := ⟨fun _ _ _ => rfl, memLp_const 0⟩
  have hcut (a : ℝ) := proj_cut μ a
  have hdiff (a : ℝ) : ProjectiveL2 μ (cut a - 1) :=
    ⟨fun r hr x => by
      change cut a (r • x) - 1 = cut a x - 1
      rw [(hcut a).1 r hr x],
      (hcut a).2.sub hone.2⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense G
  have hD : ∀ᵐ i ∂ν, ∀ g ∈ D, A i g (T 1 i) = T 1 i := by
    rw [ae_ball_iff hDc]
    intro g _
    exact (hAct g 1 hone hone).mono fun i hi => hi.symm
  have hfix : ∀ᵐ i ∂ν, ∀ g, A i g (T 1 i) = T 1 i := by
    filter_upwards [hIrred, hD] with i hi hDi g
    exact congrFun (Continuous.ext_on hDd (hi.1 (T 1 i)) continuous_const hDi) g
  have hshift (a : ℝ) : ∀ᵐ i ∂ν, T (cut (-a)) i = A i (shift a) (T (cut 0) i) := by
    have hp : ProjectiveL2 μ (cut 0 ∘ act (shift a)) := by
      rw [cut_comp_shift]
      exact hcut _
    simpa only [cut_comp_shift] using hAct (shift a) (cut 0) (hcut 0) hp
  have hneg : Tendsto (fun n : ℕ => ∫ x, ‖cut (-(n : ℝ)) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    apply integral_sq_to_zero μ _ (fun n => measurable_cut _)
    · intro n x
      unfold cut
      split <;> simp
    · apply Eventually.of_forall
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt (-(x.1.1 / x.2))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hlt : ¬ x.1.1 / x.2 < -(n : ℝ) := by linarith
      simp [cut, hlt]
  have hpos : Tendsto (fun n : ℕ => ∫ x, ‖(cut (n : ℝ) - 1) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    apply integral_sq_to_zero μ _ (fun n => (measurable_cut _).sub measurable_const)
    · intro n x
      change ‖cut (n : ℝ) x - (1 : ℂ)‖ ^ 2 ≤ 1
      unfold cut
      split <;> simp
    · filter_upwards [hz] with x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (x.1.1 / x.2)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hlt : x.1.1 / x.2 < (n : ℝ) := hN.trans_le hNn
      change cut (n : ℝ) x - (1 : ℂ) = 0
      simp [cut, hx, hlt]
  have hint := (hBound 1 hone).1
  have hineq (n : ℕ) :
      ∫ i, ‖T 1 i‖ ^ 2 ∂ν ≤
        (2 * C) * (∫ x, ‖cut (-(n : ℝ)) x‖ ^ 2 ∂μ) +
        (2 * C) * (∫ x, ‖(cut (n : ℝ) - 1) x‖ ^ 2 ∂μ) := by
    have hpt : ∀ᵐ i ∂ν, ‖T 1 i‖ ^ 2 ≤
        2 * ‖T (cut (-(n : ℝ))) i‖ ^ 2 + 2 * ‖T (cut (n : ℝ) - 1) i‖ ^ 2 := by
      filter_upwards [hIrred, hfix, hshift (n : ℝ), hshift (-(n : ℝ)),
        hSub (cut (n : ℝ)) 1 (hcut _) hone] with i hi hfi hn hp hs
      by_cases hv : T 1 i = 0
      · simp only [hv, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
      have hid := fixed_action hi hv hfi
      have heq : T (cut (n : ℝ)) i = T (cut (-(n : ℝ))) i := by
        rw [hid] at hn hp
        rw [neg_neg] at hp
        exact hp.trans hn.symm
      have ht : ‖T 1 i‖ ≤ ‖T (cut (-(n : ℝ))) i‖ + ‖T (cut (n : ℝ) - 1) i‖ := by
        calc
          ‖T 1 i‖ = ‖T (cut (n : ℝ)) i - T (cut (n : ℝ) - 1) i‖ := by
            rw [hs, sub_sub_cancel]
          _ ≤ _ := heq ▸ norm_sub_le _ _
      calc
        ‖T 1 i‖ ^ 2 ≤ (‖T (cut (-(n : ℝ))) i‖ + ‖T (cut (n : ℝ) - 1) i‖) ^ 2 := by
          gcongr
        _ ≤ _ := by
          nlinarith [sq_nonneg (‖T (cut (-(n : ℝ))) i‖ - ‖T (cut (n : ℝ) - 1) i‖)]
    obtain ⟨hl, hlb⟩ := hBound (cut (-(n : ℝ))) (hcut _)
    obtain ⟨hr, hrb⟩ := hBound (cut (n : ℝ) - 1) (hdiff _)
    have h := integral_mono_ae hint ((hl.const_mul 2).add (hr.const_mul 2)) hpt
    simp only [Pi.add_apply] at h
    rw [integral_add (hl.const_mul 2) (hr.const_mul 2), integral_const_mul, integral_const_mul] at h
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (2 * C) * (∫ x, ‖cut (-(n : ℝ)) x‖ ^ 2 ∂μ) +
      (2 * C) * (∫ x, ‖(cut (n : ℝ) - 1) x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa using (hneg.const_mul (2 * C)).add (hpos.const_mul (2 * C))
  have hsquare : ∫ i, ‖T 1 i‖ ^ 2 ∂ν = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hineq)
      (integral_nonneg fun _ => sq_nonneg _)
  have hT1 : ∀ᵐ i ∂ν, T 1 i = 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun i => sq_nonneg ‖T 1 i‖) hint).mp hsquare
    filter_upwards [hh] with i hi
    simpa using hi
  refine ⟨hT1, ?_⟩
  rintro ⟨R, hR, hInv⟩
  have hT0 : ∀ᵐ i ∂ν, T 0 i = 0 := by simpa using hSub 1 1 hone hone
  have hT : ∀ᵐ i ∂ν, T 1 i = T 0 i := by
    filter_upwards [hT1, hT0] with i h1 h0
    rw [h1, h0]
  have heq : (1 : X → ℂ) =ᵐ[μ] 0 :=
    (hInv 1 hone).symm.trans ((hR _ _ hT).trans (hInv 0 hzero))
  have hm : μ Set.univ = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using heq
  exact hμ (Measure.measure_univ_eq_zero.mp hm)
