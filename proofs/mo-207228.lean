import OMAStatements.S_mo_207228

noncomputable section
open ProbabilityTheory MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open OMA.S_mo_207228

namespace OMA.Mo207228Proof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
private theorem noLimit (hb : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a) := by
  let r (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ≥0) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hrt : Tendsto r atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp hcast
  have hrs : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (hrt.mono_right nhdsWithin_le_nhds)
  let Z (n : ℕ) (ω : Ω) : ℝ :=
    (√(r n : ℝ))⁻¹ * (B (t + r n) ω - B t ω)
  have hlaw (n : ℕ) : HasLaw (Z n) (gaussianReal 0 1) P := by
    have hd : nndist ((t + r n : ℝ≥0) : ℝ) (t : ℝ) = r n := by
      rw [nndist_dist, Real.dist_eq, NNReal.coe_add, add_sub_cancel_left,
        abs_of_nonneg (NNReal.coe_nonneg _), Real.toNNReal_coe]
    have h := gaussianReal_const_mul
      (hb.toIsPreBrownianReal.hasLaw_sub (t + r n) t)
      (√(r n : ℝ))⁻¹
    change HasLaw (Z n) (gaussianReal _ (_ * nndist ((t + r n : ℝ≥0) : ℝ) (t : ℝ))) P at h
    rw [hd, mul_zero] at h
    have hv : (NNReal.mk (((√(r n : ℝ))⁻¹)^2) (sq_nonneg _)) * r n = 1 := by
      apply NNReal.eq
      push_cast
      rw [inv_pow, Real.sq_sqrt (NNReal.coe_nonneg _), inv_mul_cancel₀]
      exact_mod_cast (hr n).ne'
    simpa only [hv] using h
  let D (k : ℕ) : Set ℝ := {x | |x| ≤ (r k : ℝ)}
  have hmD (k : ℕ) : MeasurableSet (D k) := measurableSet_le measurable_id.abs measurable_const
  have hanti : Antitone D := by
    intro i j hij x hx
    change |x| ≤ (r i : ℝ)
    change |x| ≤ (r j : ℝ) at hx
    apply hx.trans
    exact NNReal.coe_le_coe.mpr (inv_anti₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1))
  let A (k N : ℕ) : Set Ω := ⋂ n ≥ N, Z n ⁻¹' D k
  have hA (k N : ℕ) : P (A k N) ≤ gaussianReal 0 1 (D k) := by
    calc
      P (A k N) ≤ P (Z N ⁻¹' D k) :=
        measure_mono (iInter₂_subset N le_rfl)
      _ = gaussianReal 0 1 (D k) := (hlaw N).measure_eq (hmD k)
  have hmono (k : ℕ) : Monotone (A k) := by
    intro i j hij x hx
    simp only [A, mem_iInter, mem_preimage] at hx ⊢
    exact fun n hn => hx n (hij.trans hn)
  let E : Set Ω := ⋂ k, ⋃ N, A k N
  have hzero : (⋂ k, D k) = ({0} : Set ℝ) := by
    ext x
    simp only [mem_iInter, D, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hx => abs_eq_zero.mp (le_antisymm
      (ge_of_tendsto hrs (Eventually.of_forall hx)) (abs_nonneg _)),
      fun hx k => by simp [hx]⟩
  have hE : P E = 0 := by
    apply le_antisymm _ bot_le
    calc
      P E ≤ ⨅ k, gaussianReal 0 1 (D k) := by
        apply le_iInf
        intro k
        exact (measure_mono (iInter_subset _ k)).trans (by
          rw [(hmono k).measure_iUnion]
          exact iSup_le (hA k))
      _ = gaussianReal 0 1 (⋂ k, D k) :=
        (hanti.measure_iInter (fun k => (hmD k).nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩).symm
      _ = 0 := by
        rw [hzero]
        exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have he : ∀ᵐ ω ∂P, ω ∉ E := by rw [ae_iff]; simpa using hE
  filter_upwards [he] with ω hω a ha
  have hq := ha.comp hrt
  have hz : Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    have hmul := (Real.continuous_sqrt.continuousAt.tendsto.comp hrs).mul
      (hq.sub_const c)
    rw [Real.sqrt_zero, zero_mul] at hmul
    convert hmul using 1
    ext n
    have hp : (0 : ℝ) < r n := hr n
    have hs := Real.sq_sqrt hp.le
    have hsn := (Real.sqrt_pos.2 hp).ne'
    dsimp [Z, quotient, X]
    field_simp
    calc
      _ = (B (t + r n) ω - B t ω) * (r n : ℝ) := by ring
      _ = _ := by rw [hs]; ring
  apply hω
  simp only [E, A, mem_iInter, mem_iUnion, mem_preimage]
  intro k
  exact eventually_atTop.1 ((tendsto_order.1 (continuous_abs.continuousAt.tendsto.comp hz)).2
    (r k : ℝ) (by simpa using hr k) |>.mono fun n hn => hn.le)

private theorem discountMoment :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, Real.exp (-s) * s) = 1 := by
  have he : (2 : ℝ) - 1 = 1 := by norm_num
  have h : Real.Gamma 2 = 1 := by simpa only [Nat.cast_one, Nat.factorial_one, one_add_one_eq_two] using Real.Gamma_nat_eq_factorial 1
  exact ⟨by simpa only [he, Real.rpow_one] using
    Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num),
    by simpa only [he, Real.rpow_one, h] using
      (Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)).symm⟩

private theorem absMoment [IsProbabilityMeasure P] (hb : IsBrownianReal B P)
    (u : ℝ≥0) (hi : Integrable (B u) P) :
    (∫ ω, |B u ω| ∂P) ≤ 1 + (u : ℝ) := by
  have law := hb.toIsPreBrownianReal.hasLaw_eval u
  have hmean : (∫ ω, B u ω ∂P) = 0 := law.integral_eq.trans integral_id_gaussianReal
  have hv := variance_map (X := id) (Y := B u) measurable_id.aemeasurable law.aemeasurable
  change Var[id; P.map (B u)] = Var[B u; P] at hv
  rw [law.map_eq, variance_id_gaussianReal, variance_eq_integral law.aemeasurable,
    hmean] at hv
  simp only [sub_zero] at hv
  have hmem : MemLp (B u) 2 P := by
    have hg : MemLp id 2 (gaussianReal 0 u) := by
      exact memLp_id_gaussianReal' 2 (by simp)
    rw [← law.map_eq] at hg
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable law.aemeasurable).1 hg
  calc
    _ ≤ ∫ ω, (1 + B u ω ^ 2) ∂P :=
      integral_mono hi.abs ((integrable_const _).add hmem.integrable_sq) (fun ω => by
        rcases abs_cases (B u ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          nlinarith [sq_nonneg (B u ω - 1), sq_nonneg (B u ω + 1)])
    _ = _ := by rw [integral_add (integrable_const _) hmem.integrable_sq, ← hv]; simp

private theorem payoffResult [IsProbabilityMeasure P] (hb : IsBrownianReal B P)
    (c : ℝ) (t : ℝ≥0) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (hM : Martingale B F P)
    (hB : Measurable (Function.uncurry B)) :
    Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let f (s : ℝ) (ω : Ω) := Real.exp (-s) * (X B c (t + s.toNNReal) ω - c)
  have he : Integrable (fun s : ℝ => Real.exp (-s)) ν := integrableOn_exp_neg_Ioi 0
  have hs : Integrable (fun s : ℝ => Real.exp (-s) * s) ν := discountMoment.1
  have hf : Measurable (Function.uncurry f) := by
    have hu : Measurable (fun z : ℝ × Ω => (t + z.1.toNNReal, z.2)) := by fun_prop
    have hcomp := hB.comp hu
    change Measurable (fun z : ℝ × Ω => B (t + z.1.toNNReal) z.2) at hcomp
    dsimp [Function.uncurry, f, X]
    fun_prop
  have hi (u : ℝ≥0) (d : ℝ) : Integrable (fun ω => B u ω + d) P :=
    (hM.integrable u).add (integrable_const d)
  have hfi (s : ℝ) : Integrable (f s) P := by
    convert (hi (t + s.toNNReal) (c * ((t + s.toNNReal : ℝ≥0) : ℝ) - c)).const_mul
      (Real.exp (-s)) using 1
    ext ω
    dsimp [f, X]
    ring
  have hprod : Integrable (Function.uncurry f) (ν.prod P) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hfi, ?_⟩
    let a : ℝ := 1 + (t : ℝ) + |c| * ((t : ℝ) + 1)
    let b : ℝ := 1 + |c|
    refine ((he.const_mul a).add (hs.const_mul b)).mono' ?_ ?_
    · exact (hf.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hpos
    let u := t + s.toNNReal
    have hu : (u : ℝ) = (t : ℝ) + s := by
      change ((t + s.toNNReal : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_add, Real.coe_toNNReal _ (le_of_lt hpos)]
    have hh : Integrable (fun ω => |B u ω| + (|c| * (u : ℝ) + |c|)) P :=
      (hM.integrable u).abs.add (integrable_const _)
    change ‖∫ ω, ‖f s ω‖ ∂P‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ ω, Real.exp (-s) * (|B u ω| + (|c| * (u : ℝ) + |c|)) ∂P := by
        apply integral_mono (hfi s).norm (hh.const_mul _)
        intro ω
        change ‖Real.exp (-s) * (B u ω + c * (u : ℝ) - c)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc
          _ ≤ |B u ω + c * (u : ℝ)| + |c| := abs_sub _ _
          _ ≤ _ := by
            have hc : |c * (u : ℝ)| = |c| * (u : ℝ) := by
              rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg u)]
            simpa only [hc, add_assoc] using
              add_le_add_left (abs_add_le (B u ω) (c * (u : ℝ))) |c|
      _ ≤ Real.exp (-s) * (1 + (u : ℝ) + (|c| * (u : ℝ) + |c|)) := by
        rw [integral_const_mul, integral_add (hM.integrable u).abs (integrable_const _)]
        simp [integral_const]
        exact mul_le_mul_of_nonneg_left (add_le_add_left
          (absMoment hb u (hM.integrable u)) _) (Real.exp_pos _).le
      _ = a * Real.exp (-s) + b * (Real.exp (-s) * s) := by
        rw [hu]
        dsimp [a, b]
        ring
  have hp : Integrable (payoff B c t) P := hprod.integral_prod_right
  refine ⟨hp, ?_⟩
  have hXt : Integrable (X B c t) P := hi t _
  have hm := F.le t
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hp (fun _ _ _ => hXt.integrableOn) ?_ ?_
  · intro S hS _
    have hpr : Integrable (Function.uncurry f) (ν.prod (P.restrict S)) :=
      hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    change (∫ ω in S, X B c t ω ∂P) =
      ∫ ω in S, (∫ s, f s ω ∂ν) ∂P
    rw [← integral_integral_swap hpr]
    let K := ∫ ω in S, X B c t ω ∂P
    change K = ∫ s, (∫ ω in S, f s ω ∂P) ∂ν
    have hBS (s : ℝ) : (∫ ω in S, B (t + s.toNNReal) ω ∂P) =
        ∫ ω in S, B t ω ∂P := by
      rw [← setIntegral_condExp hm (hM.integrable (t + s.toNNReal)) hS]
      exact integral_congr_ae (ae_restrict_of_ae
        (hM.condExp_ae_eq (le_add_of_nonneg_right bot_le)))
    have hlin : (fun s => ∫ ω in S, f s ω ∂P) =ᵐ[ν]
        fun s => Real.exp (-s) * K +
          (P.real S * c) * (Real.exp (-s) * s - Real.exp (-s)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hpos
      have hcoe : ((t + s.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) + s := by
        rw [NNReal.coe_add, Real.coe_toNNReal _ (le_of_lt hpos)]
      change _ = _
      simp only [f, integral_const_mul, K, X]
      have h₁ : (fun ω => B (t + s.toNNReal) ω + c * (↑(t + s.toNNReal) : ℝ) - c) =
          fun ω => B (t + s.toNNReal) ω + (c * (↑(t + s.toNNReal) : ℝ) - c) := by
        ext ω
        ring
      rw [h₁, integral_add (hM.integrable _).integrableOn (integrable_const _), hBS,
        integral_add (hM.integrable _).integrableOn (integrable_const _), hcoe]
      simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      ring
    have hd : Integrable (fun s => Real.exp (-s) * s - Real.exp (-s)) ν := hs.sub he
    rw [integral_congr_ae hlin, integral_add (he.mul_const K) (hd.const_mul _),
      integral_mul_const, integral_const_mul]
    have hd' := integral_sub hs he
    change (∫ s, Real.exp (-s) * s - Real.exp (-s) ∂ν) = _ at hd'
    rw [hd']
    change K = (∫ s in Ioi (0 : ℝ), Real.exp (-s)) * K +
      P.real S * c * ((∫ s in Ioi (0 : ℝ), Real.exp (-s) * s) -
        ∫ s in Ioi (0 : ℝ), Real.exp (-s))
    rw [integral_exp_neg_Ioi_zero, discountMoment.2]
    ring
  · exact ((hM.stronglyAdapted t).add stronglyMeasurable_const).aestronglyMeasurable

private theorem quotientResult [IsProbabilityMeasure P]
    (c : ℝ) (t : ℝ≥0) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (hM : Martingale B F P)
    (h : ℝ≥0) (hh : 0 < h) :
    P[quotient B c t h | F t] =ᵐ[P] fun _ => c := by
  let d : Ω → ℝ := B (t + h) + -B t
  let k : ℝ := (h : ℝ)⁻¹
  have hd : Integrable d P := (hM.integrable _).add (hM.integrable _).neg
  have he : P[d | F t] =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [condExp_add (hM.integrable (t + h)) (hM.integrable t).neg (F t),
      condExp_neg (B t) (F t),
      hM.condExp_ae_eq (le_add_of_nonneg_right hh.le : t ≤ t + h),
      hM.condExp_ae_eq (le_refl t)] with ω e₁ e₂ e₃ e₄
    change P[d | F t] ω = 0
    rw [e₁, Pi.add_apply, e₂, Pi.neg_apply, e₃, e₄, add_neg_cancel]
  have hq : quotient B c t h = k • d + (fun _ => c) := by
    ext ω
    have hh' : (0 : ℝ) < h := hh
    change (B (t+h) ω + c * ((t+h : ℝ≥0) : ℝ) - (B t ω + c * (t : ℝ))) /
      (h : ℝ) = (h : ℝ)⁻¹ * (B (t+h) ω + -B t ω) + c
    rw [NNReal.coe_add]
    field_simp [hh'.ne']; ring
  rw [hq]
  filter_upwards [condExp_add (hd.smul k) (integrable_const c) (F t),
    condExp_smul k d (F t), he] with ω e₁ e₂ e₃
  have hc : P[(fun _ : Ω => c) | F t] = fun _ => c := condExp_const (F.le t) c
  rw [e₁, Pi.add_apply, e₂, Pi.smul_apply, e₃, Pi.zero_apply, smul_zero, hc, zero_add]

end OMA.Mo207228Proof

open OMA.Mo207228Proof in
theorem OMA.solution : type_of% @OMA.S_mo_207228.main := by
  intro Ω m P hP B hb c t
  refine ⟨?_, noLimit hb c t, ?_⟩
  · intro h n p hp₀ hpn ω
    simp only [deriv_id, one_mul]
    have ht (f : ℕ → ℝ) (n : ℕ) :
        (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [ht (fun i => X B c (p i) ω), hp₀, hpn]
  · intro F hM hB
    obtain ⟨hi, he⟩ := payoffResult hb c t F hM hB
    exact ⟨hi, he, quotientResult c t F hM⟩
