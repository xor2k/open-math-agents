import OMAStatements.S_mo_401739
import Mathlib

open MeasureTheory Topology
open scoped ContDiff
open OMA.S_mo_401739 OMA.S_mo_401739.Gas

namespace OMA_Helpers
variable {n : ℕ}

lemma param (R h α β : Space n → ℝ) (κ μ : ℝ) (K : Set (Space n)) (hK : IsCompact K)
    (hR : Continuous R) (hh : Continuous h) (hα : Continuous α) (hβ : Continuous β)
    (h0 : ∀ x, x ∉ K → h x = 0) (α0 : ∀ x, x ∉ K → α x = 0) (β0 : ∀ x, x ∉ K → β x = 0) :
    HasDerivAt (fun t : ℝ => ∫ x, R x * ((1 + t * h x) ^ (-κ) *
      (1 + (t * α x + t ^ 2 * β x)) ^ μ - 1)) (∫ x, R x * (-κ * h x + μ * α x)) 0 := by
  let F' : ℝ → Space n → ℝ := fun t x => R x *
    ((h x * (-κ) * (1 + t * h x) ^ (-κ - 1)) * (1 + (t * α x + t ^ 2 * β x)) ^ μ +
      (1 + t * h x) ^ (-κ) * ((α x + 2 * t * β x) * μ * (1 + (t * α x + t ^ 2 * β x)) ^ (μ - 1)))
  let Ω : Set (ℝ × Space n) :=
    {p | 0 < 1 + p.1 * h p.2} ∩ {p | 0 < 1 + (p.1 * α p.2 + p.1 ^ 2 * β p.2)}
  have hΩ : IsOpen Ω := by
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨u, v, hu, hv, h0u, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK hΩ (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht' : t = 0 := ht
      subst ht'
      constructor <;> simp)
  obtain ⟨ε, hε, hεu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (h0u rfl))
  have hsub : Metric.closedBall (0 : ℝ) ε ×ˢ K ⊆ Ω := (Set.prod_mono hεu hKv).trans huv
  have hcont : ContinuousOn (fun p : ℝ × Space n => F' p.1 p.2)
      (Metric.closedBall (0 : ℝ) ε ×ˢ K) := by
    have c1 : ∀ s : ℝ, ContinuousOn (fun p : ℝ × Space n => (1 + p.1 * h p.2) ^ s)
        (Metric.closedBall (0 : ℝ) ε ×ˢ K) := fun s =>
      ContinuousOn.rpow_const (by fun_prop) (fun p hp => Or.inl (hsub hp).1.ne')
    have c2 : ∀ s : ℝ, ContinuousOn
        (fun p : ℝ × Space n => (1 + (p.1 * α p.2 + p.1 ^ 2 * β p.2)) ^ s)
        (Metric.closedBall (0 : ℝ) ε ×ˢ K) := fun s =>
      ContinuousOn.rpow_const (by fun_prop) (fun p hp => Or.inl (hsub hp).2.ne')
    have c3 := c1 (-κ - 1)
    have c4 := c1 (-κ)
    have c5 := c2 μ
    have c6 := c2 (μ - 1)
    have e1 : ContinuousOn (fun p : ℝ × Space n => R p.2) (Metric.closedBall (0 : ℝ) ε ×ˢ K) := by
      fun_prop
    have e2 : ContinuousOn (fun p : ℝ × Space n => h p.2 * (-κ))
      (Metric.closedBall (0 : ℝ) ε ×ˢ K) := by fun_prop
    have e3 : ContinuousOn (fun p : ℝ × Space n => (α p.2 + 2 * p.1 * β p.2) * μ)
      (Metric.closedBall (0 : ℝ) ε ×ˢ K) := by fun_prop
    exact e1.mul (((e2.mul c3).mul c5).add (c4.mul (e3.mul c6)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) ε).prod hK).exists_bound_of_continuousOn hcont
  have hmR := hR.measurable
  have hmh := hh.measurable
  have hmα := hα.measurable
  have hmβ := hβ.measurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (t : ℝ) x => R x * ((1 + t * h x) ^ (-κ) *
      (1 + (t * α x + t ^ 2 * β x)) ^ μ - 1)) (F' := F') (x₀ := 0)
    (bound := K.indicator (fun _ => C)) (Metric.closedBall_mem_nhds (0 : ℝ) hε)
    (Filter.Eventually.of_forall fun t => by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (by simp)
    (by
      apply Measurable.aestronglyMeasurable
      simp only [F']
      fun_prop)
    (Filter.Eventually.of_forall fun x t ht => by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        exact hC (t, x) ⟨ht, hx⟩
      · rw [Set.indicator_of_notMem hx]
        simp [F', h0 x hx, α0 x hx, β0 x hx])
    ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun x t ht => by
      by_cases hx : x ∈ K
      · have hp := hsub (show (t, x) ∈ _ from ⟨ht, hx⟩)
        have d1 : HasDerivAt (fun t : ℝ => 1 + t * h x) (h x) t := by
          simpa using ((hasDerivAt_id t).mul_const (h x)).const_add 1
        have d2 : HasDerivAt (fun t : ℝ => 1 + (t * α x + t ^ 2 * β x)) (α x + 2 * t * β x) t := by
          simpa using (((hasDerivAt_id t).mul_const (α x)).add
            ((hasDerivAt_pow 2 t).mul_const (β x))).const_add 1
        exact (((d1.rpow_const (p := -κ) (Or.inl hp.1.ne')).mul
          (d2.rpow_const (p := μ) (Or.inl hp.2.ne'))).sub_const 1).const_mul (R x)
      · simp only [F', h0 x hx, α0 x hx, β0 x hx]
        simpa using hasDerivAt_const t (0 : ℝ))
  refine key.2.congr_deriv ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp [F']
  left
  ring

lemma U_cd {v : Fin n → Space n → ℝ} (hv : ∀ i, ContDiff ℝ 1 (v i)) (i : Fin (n+1)) :
    ContDiff ℝ 1 (U v i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact contDiff_const
  · exact hv i

lemma gap_cd (c : ℝ) {v : Fin n → Space n → ℝ} (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    ContDiff ℝ 1 (gap c v) := by
  unfold gap
  exact contDiff_const.sub (ContDiff.sum fun i _ => (hv i).pow 2)

lemma flux_cd (c a : ℝ) {ρ : Space n → ℝ} {v : Fin n → Space n → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hv : ∀ i, ContDiff ℝ 1 (v i)) (hg : ∀ x, 0 < gap c v x)
    (j i : Fin (n+1)) : ContDiff ℝ 1 (flux c a ρ v j i) := by
  unfold flux
  refine ContDiff.sub (((ContDiff.div ?_ (gap_cd c hv) fun x => (hg x).ne').mul
    (U_cd hv i)).mul (U_cd hv j)) ?_
  · exact (hρ.mul contDiff_const).add (contDiff_const.mul hρ)
  · split_ifs
    · exact (contDiff_const.mul hρ).div_const _
    · exact contDiff_const

lemma D_cont {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) : Continuous (D i f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma D_supp {f : Space n → ℝ} (i : Fin (n+1)) (x : Space n) (hx : x ∉ tsupport f) :
    D i f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [D, this]

lemma metric_ne {c : ℝ} (hc : 0 < c) (j : Fin (n+1)) : metric c j ≠ 0 := by
  unfold metric
  split_ifs
  · positivity
  · norm_num

lemma parts {f φ : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (i : Fin (n+1)) :
    Integrable (fun x => f x * D i φ x) ∧ Integrable (fun x => φ x * D i f x) ∧
    ∫ x, f x * D i φ x = - ∫ x, φ x * D i f x := by
  have hDs : HasCompactSupport (D i φ) :=
    HasCompactSupport.intro hs (fun x hx => D_supp i x hx)
  have i1 : Integrable (fun x => f x * D i φ x) :=
    (hf.continuous.mul (D_cont hφ i)).integrable_of_hasCompactSupport hDs.mul_left
  have i2 : Integrable (fun x => φ x * D i f x) :=
    (hφ.continuous.mul (D_cont hf i)).integrable_of_hasCompactSupport hs.mul_right
  have i3 : Integrable (fun x => f x * φ x) :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  refine ⟨i1, i2, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := φ) (v := Pi.single i 1)
    (i2.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)) i1 i3
    (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hφ.differentiable (by norm_num) x)
  simp only [D]
  rw [this]
  simp only [mul_comm]

lemma deriv_action {c a : ℝ} (hc : 0 < c) {ρ : Space n → ℝ} {v : Fin n → Space n → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hv : ∀ i, ContDiff ℝ 1 (v i)) (hg : ∀ x, 0 < gap c v x)
    (j : Fin (n+1)) {φ : Space n → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    HasDerivAt (action c a ρ v j φ)
      (-(metric c j * ∫ x, φ x * ∑ i, D i (flux c a ρ v j i) x)) 0 := by
  let w : Space n → ℝ := fun x => ∑ i, U v i x * D i φ x
  have hw : Continuous w :=
    continuous_finset_sum _ fun i _ => (U_cd hv i).continuous.mul (D_cont hφ i)
  have w0 : ∀ x, x ∉ tsupport φ → w x = 0 := fun x hx =>
    Finset.sum_eq_zero fun i _ => by rw [D_supp i x hx, mul_zero]
  have hU := (U_cd hv j).continuous
  have hG := (gap_cd c hv).continuous
  have key := param (fun x => ρ x * c^2) (D j φ)
    (fun x => metric c j * (2 * U v j x * w x) / gap c v x)
    (fun x => metric c j * (w x)^2 / gap c v x) (a^2/c^2) ((1 + a^2/c^2)/2) (tsupport φ) hs
    (hρ.continuous.mul continuous_const) (D_cont hφ j)
    (Continuous.div (by fun_prop) hG fun x => (hg x).ne')
    (Continuous.div (by fun_prop) hG fun x => (hg x).ne')
    (D_supp j) (fun x hx => by simp [w0 x hx]) (fun x hx => by simp [w0 x hx])
  refine (key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · unfold action
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : metric c j * (2 * U v j x * (t * w x) + (t * w x)^2) / gap c v x =
      t * (metric c j * (2 * U v j x * w x) / gap c v x) +
        t^2 * (metric c j * (w x)^2 / gap c v x) := by ring
    simp only [← this, w]
  · have hp := fun i => parts (flux_cd c a hρ hv hg j i) hφ hs i
    simp only [Finset.mul_sum]
    rw [integral_finset_sum _ fun i _ => (hp i).2.1, ← mul_neg, ← Finset.sum_neg_distrib]
    simp only [← (hp _).2.2]
    rw [← integral_finset_sum _ fun i _ => (hp i).1, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hm := metric_ne hc j
    have hgx := (hg x).ne'
    have e : ∑ i, flux c a ρ v j i x * D i φ x =
        (ρ x * c^2 + a^2 * ρ x) / gap c v x * U v j x * w x -
          a^2 * ρ x / metric c j * D j φ x := by
      simp only [flux, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, w, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp
    simp only [e]
    field_simp
    ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_401739.main := by
  intro n c a hc ha ρ v hρ hv hpos hg
  constructor
  · intro H j
    have hcont : Continuous (fun x => ∑ i, D i (flux c a ρ v j i) x) :=
      continuous_finset_sum _ fun i _ => D_cont (flux_cd c a hρ hv hg j i) i
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      hcont.locallyIntegrable (fun φ hφ hs => by
        have h1 := (deriv_action (a := a) hc hρ hv hg j (hφ.of_le (by simp)) hs).unique
          (H j φ hφ hs)
        simpa [metric_ne hc j] using h1)
    have := (hcont.ae_eq_iff_eq volume continuous_const).1 hae
    exact fun x => congrFun this x
  · intro H j φ hφ hs
    have h1 := deriv_action (a := a) hc hρ hv hg j (hφ.of_le (by simp)) hs
    simpa [H j] using h1
