import OMAStatements.S_mo_450169

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory

namespace MO450169

open OMA.S_mo_450169

private def clock (t : ℝ) : ℝ := max t 0

private noncomputable def contract (h x : ℝ) : ℝ := Real.exp (-h) * x

private lemma contract_zero (x : ℝ) : contract 0 x = x := by
  simp [contract]

private lemma contract_add (a b x : ℝ) :
    contract b (contract a x) = contract (a + b) x := by
  simp [contract, Real.exp_add]
  ring

/-- Above the moving threshold, a trajectory translates with the threshold.
Below it, a trajectory contracts towards zero. -/
private noncomputable def flow (s t x : ℝ) : ℝ :=
  if x ≤ clock s then contract (clock t - clock s) x else x + (clock t - clock s)

private lemma measurable_contract (h : ℝ) : Measurable (contract h) := by
  unfold contract
  fun_prop

private lemma measurable_flow (s t : ℝ) : Measurable (flow s t) := by
  exact (measurable_contract _).piecewise measurableSet_Iic (by fun_prop)

private lemma flow_self (s x : ℝ) : flow s s x = x := by
  simp [flow, contract_zero]

private lemma flow_comp (s t u : ℝ) (hst : s ≤ t) (x : ℝ) :
    flow t u (flow s t x) = flow s u x := by
  by_cases hx : x ≤ clock s
  · have hclock : clock s ≤ clock t := max_le_max hst le_rfl
    have hexp : Real.exp (-(clock t - clock s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hbelow : contract (clock t - clock s) x ≤ clock t := by
      calc
        contract (clock t - clock s) x
            ≤ Real.exp (-(clock t - clock s)) * clock s :=
          mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
        _ ≤ 1 * clock s := mul_le_mul_of_nonneg_right hexp (le_max_right _ _)
        _ ≤ clock t := by simpa using hclock
    rw [flow, if_pos (show flow s t x ≤ clock t by simpa [flow, hx] using hbelow)]
    simp only [flow, if_pos hx, contract_add]
    congr 1
    ring
  · have habove : ¬ flow s t x ≤ clock t := by
      rw [flow, if_neg hx]
      linarith [lt_of_not_ge hx]
    rw [flow, if_neg habove]
    simp only [flow, if_neg hx]
    ring

private noncomputable def P (s t : ℝ) : Kernel ℝ ℝ :=
  Kernel.deterministic (flow s t) (measurable_flow s t)

private noncomputable def Q (h : ℝ) : Kernel ℝ ℝ :=
  Kernel.deterministic (contract h) (measurable_contract h)

private lemma transition_deterministic
    (g : ℝ → ℝ → ℝ → ℝ) (hg : ∀ s t, Measurable (g s t))
    (hself : ∀ t x, g t t x = x)
    (hcomp : ∀ s t u, s ≤ t → t ≤ u → ∀ x, g t u (g s t x) = g s u x) :
    IsTransitionFamily (fun s t ↦ Kernel.deterministic (g s t) (hg s t)) := by
  refine ⟨fun s t _ => Kernel.isMarkovKernel_deterministic (hg s t), ?_, ?_⟩
  · intro t
    exact Kernel.deterministic_congr (funext (hself t))
  · intro s t u hst htu
    rw [Kernel.deterministic_comp_deterministic]
    exact Kernel.deterministic_congr (funext (hcomp s t u hst htu))

private lemma transition_P : IsTransitionFamily P :=
  transition_deterministic flow measurable_flow flow_self (fun s t u hst _ ↦ flow_comp s t u hst)

private lemma transition_Q : IsTransitionFamily (fun s t ↦ Q (t - s)) := by
  refine transition_deterministic (fun s t ↦ contract (t - s))
    (fun s t ↦ measurable_contract (t - s)) (fun t x ↦ by simp [contract_zero]) ?_
  intro s t u _ _ x
  rw [contract_add, show t - s + (u - t) = u - s by ring]

private lemma contract_generator (f : BoundedContinuousFunction ℝ ℝ)
    (hf : Differentiable ℝ f) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ (f (contract h x) - f x) / h) (𝓝[>] 0) (𝓝 (deriv f x * -x)) := by
  have hc : HasDerivAt (fun h : ℝ ↦ contract h x) (-x) 0 := by
    simpa [contract] using (((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0
      ((hasDerivAt_id (0 : ℝ)).neg)).mul_const x)
  have hd : HasDerivAt (fun h : ℝ ↦ f (contract h x)) (deriv f x * -x) 0 :=
    (hf x).hasDerivAt.comp_of_eq 0 hc (contract_zero x).symm
  simpa [contract_zero, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right

private noncomputable def A (t : ℝ) (f : BoundedContinuousFunction ℝ ℝ) (x : ℝ) : ℝ :=
  if x ≤ clock t then deriv f x * -x else deriv f x

private lemma generator_P : HasGenerator P A := by
  intro t ht f hf x
  have heq : ∀ᶠ h : ℝ in 𝓝[>] 0, clock (t + h) - clock t = h := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hh
    have hp : 0 < h := hh
    simp only [clock, max_eq_left ht, max_eq_left (by linarith : 0 ≤ t + h)]
    ring
  by_cases hx : x ≤ clock t
  · simp only [A, if_pos hx]
    refine (contract_generator f hf x).congr' ?_
    filter_upwards [heq] with h hh
    simp [P, flow, hx, hh]
  · simp only [A, if_neg hx]
    have hd := (hf x).hasDerivAt.tendsto_slope_zero_right
    refine hd.congr' ?_
    filter_upwards [heq] with h hh
    simp [P, flow, hx, hh, div_eq_mul_inv, mul_comm]

private lemma generator_Q :
    HasGenerator (fun s t ↦ Q (t - s)) (fun _ f x ↦ deriv f x * -x) := by
  intro t _ f hf x
  simpa [Q, show ∀ h : ℝ, t + h - t = h from fun h ↦ by ring] using contract_generator f hf x

private lemma invariant_Q (t : ℝ) : (Q t).Invariant (Measure.dirac 0) := by
  rw [Kernel.Invariant, Measure.dirac_bind (Q t).measurable]
  simp [Q, Kernel.deterministic_apply, contract]

end MO450169

open MO450169 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  let μ : Measure ℝ := Measure.dirac 0
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let F : Filtration ℝ (inferInstance : MeasurableSpace ℝ) := ⊤
  let X : ℝ → ℝ → ℝ := fun t _ ↦ clock t + 1
  have hlim := h μ F X P Q A (fun f x ↦ deriv f x * -x) 0 transition_P transition_Q
    (fun _ ↦ measurable_const) (Eventually.of_forall fun _ ↦ by
      change Continuous (fun t : ℝ ↦ max t 0 + 1)
      fun_prop)
    (by
      intro s t _ _ f
      simp only [X, MeasureTheory.condExp_const (F.le s), P, Kernel.integral_deterministic]
      have hgt : ¬ clock s + 1 ≤ clock s := by linarith
      simp [flow, hgt, show clock s + 1 + (clock t - clock s) = clock t + 1 by ring])
    generator_P generator_Q
    (by
      intro f _ x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop x] with t ht
      exact (if_pos (ht.trans (le_max_left t 0))).symm)
    (fun t _ ↦ invariant_Q t)
  have hnot : ¬ Tendsto (fun t : ℝ ↦ clock t + 1) atTop (𝓝 0) := by
    intro ht
    have hlt : ∀ᶠ t : ℝ in atTop, clock t + 1 < 1 := ht.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hlt
    obtain ⟨t, ht⟩ := hlt
    have hnonneg : 0 ≤ clock t := le_max_right t 0
    linarith [ht t le_rfl]
  have hfalse : ∀ᵐ _ ∂μ, False := hlim.mono fun _ hw ↦ hnot hw
  simp [μ] at hfalse
