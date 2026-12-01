import OMAStatements.S_mo_328622

namespace OMA.Mo328622

open scoped NNReal

open MeasureTheory ProbabilityTheory Finset
open OMA.S_mo_328622

private lemma normalizedLaw_gaussian {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    normalizedLaw (fun _ : Fin n => gaussianReal 0 v) = gaussianReal 0 v := by
  have hsum : (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (fun x => ∑ i, x i) =
      gaussianReal 0 (n * v) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_sum_pi_eq_prod]
    simp only [prod_apply, prod_const, card_univ, Fintype.card_fin, charFun_gaussianReal,
      Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map
    ((fun y : ℝ => y / Real.sqrt n) ∘ (fun x : Fin n → ℝ => ∑ i, x i)) = _
  rw [← Measure.map_map (f := fun x : Fin n → ℝ => ∑ i, x i)
    (g := fun y : ℝ => y / Real.sqrt n) (by fun_prop) (by fun_prop), hsum,
    gaussianReal_map_div_const, zero_div]
  congr 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  ext
  push_cast
  rw [Real.sq_sqrt hnR.le, mul_comm, mul_div_cancel_right₀ _ hnR.ne']

private lemma costs_bddBelow (μ ν : Measure ℝ) : BddBelow (costs μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, _, _, _, rfl⟩
  exact integral_nonneg (fun p => abs_nonneg (p.1 - p.2))

private lemma transport_le_of_costs {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (r : Fin n → ℝ)
    (hr : ∀ i, r i ∈ costs (μ i) (gaussianReal 0 1)) :
    wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤ (∑ i, r i) / Real.sqrt n := by
  classical
  choose γ hfst hsnd hint hcost using hr
  have (i : Fin n) : IsProbabilityMeasure ((γ i).map Prod.fst) := hfst i ▸ inferInstance
  have (i : Fin n) : IsProbabilityMeasure ((γ i).map Prod.snd) := hsnd i ▸ inferInstance
  have (i : Fin n) : IsProbabilityMeasure (γ i) := Measure.isProbabilityMeasure_of_map Prod.fst
  let P := Measure.pi γ
  let F (x : Fin n → ℝ) : ℝ := (∑ i, x i) / Real.sqrt n
  let A (z : Fin n → ℝ × ℝ) (i : Fin n) := (z i).1
  let B (z : Fin n → ℝ × ℝ) (i : Fin n) := (z i).2
  let T (z : Fin n → ℝ × ℝ) : ℝ × ℝ := (F (A z), F (B z))
  have mF : Measurable F := by dsimp [F]; fun_prop
  have mA : Measurable A := by dsimp [A]; fun_prop
  have mB : Measurable B := by dsimp [B]; fun_prop
  have mT : Measurable T := (mF.comp mA).prodMk (mF.comp mB)
  have mcost : Measurable cost := by unfold cost; fun_prop
  have hmarg₁ : (P.map T).map Prod.fst = normalizedLaw μ := by
    rw [Measure.map_map measurable_fst mT]
    change P.map (F ∘ A) = _
    rw [← Measure.map_map mF mA]
    have hp : P.map A = Measure.pi μ := by
      rw [show P.map A = Measure.pi (fun i => (γ i).map Prod.fst) from
        Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
      exact congrArg Measure.pi (funext hfst)
    rw [hp]
    rfl
  have hmarg₂ : (P.map T).map Prod.snd = gaussianReal 0 1 := by
    rw [Measure.map_map measurable_snd mT]
    change P.map (F ∘ B) = _
    rw [← Measure.map_map mF mB]
    have hp : P.map B = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      rw [show P.map B = Measure.pi (fun i => (γ i).map Prod.snd) from
        Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
      exact congrArg Measure.pi (funext hsnd)
    rw [hp]
    exact normalizedLaw_gaussian hn 1
  have hint_eval (i : Fin n) : Integrable (fun z => cost (z i)) P := by
    apply (integrable_map_measure mcost.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1
    rw [(measurePreserving_eval γ i).map_eq]
    exact hint i
  have hbound (z : Fin n → ℝ × ℝ) :
      cost (T z) ≤ (∑ i, cost (z i)) / Real.sqrt n := by
    change |(∑ i, (z i).1) / Real.sqrt n - (∑ i, (z i).2) / Real.sqrt n| ≤ _
    rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← sum_sub_distrib]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
  have hsum : Integrable (fun z => (∑ i, cost (z i)) / Real.sqrt n) P :=
    (integrable_finsetSum univ (fun i _ => hint_eval i)).div_const _
  have hint_T : Integrable (fun z => cost (T z)) P :=
    hsum.mono_nonneg (mcost.comp mT).aestronglyMeasurable
      (ae_of_all _ (fun z => abs_nonneg ((T z).1 - (T z).2))) (ae_of_all _ hbound)
  have hint_map : Integrable cost (P.map T) :=
    (integrable_map_measure mcost.aestronglyMeasurable mT.aemeasurable).2 hint_T
  have heval (i : Fin n) : (∫ z, cost (z i) ∂P) = r i := by
    rw [← hcost i, ← (measurePreserving_eval γ i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable mcost.aestronglyMeasurable]
  calc
    wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤ ∫ p, cost p ∂(P.map T) :=
      csInf_le (costs_bddBelow _ _) ⟨P.map T, hmarg₁, hmarg₂, hint_map, rfl⟩
    _ = ∫ z, cost (T z) ∂P := integral_map mT.aemeasurable mcost.aestronglyMeasurable
    _ ≤ ∫ z, (∑ i, cost (z i)) / Real.sqrt n ∂P := integral_mono hint_T hsum hbound
    _ = (∑ i, r i) / Real.sqrt n := by
      rw [integral_div, integral_finsetSum _ (fun i _ => hint_eval i)]
      simp_rw [heval]

private lemma transport_bound {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hne : ∀ i, (costs (μ i) (gaussianReal 0 1)).Nonempty) :
    wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤
      (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply (le_div_iff₀ hs).2
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hδ : 0 < ε / (n : ℝ) := div_pos hε hnR
  choose r hmem hr using fun i => exists_lt_of_csInf_lt (hne i)
    (lt_add_of_pos_right (wassersteinOne (μ i) (gaussianReal 0 1)) hδ)
  refine ((le_div_iff₀ hs).1 (transport_le_of_costs hn μ r hmem)).trans_lt ?_
  calc
    ∑ i, r i < ∑ i, (wassersteinOne (μ i) (gaussianReal 0 1) + ε / (n : ℝ)) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hr i)
    _ = (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) + ε := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hnR.ne']

end OMA.Mo328622

open MeasureTheory ProbabilityTheory OMA.S_mo_328622 OMA.Mo328622 in
theorem OMA.solution : type_of% @OMA.S_mo_328622.main := by
  constructor
  · intro n hn μ _ hne
    exact transport_bound hn μ hne
  · intro D hD C
    obtain ⟨n, hnC⟩ := exists_nat_gt (C ^ 2)
    have hnR : (0 : ℝ) < n := (sq_nonneg C).trans_lt hnC
    have hn : 0 < n := by exact_mod_cast hnR
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hne : gaussianReal 0 2 ≠ gaussianReal 0 1 := by
      intro h
      have hv := (gaussianReal_ext_iff.mp h).2
      norm_num at hv
    refine ⟨n, hn, fun _ => gaussianReal 0 2, fun _ => inferInstance, ?_, ?_⟩
    · simp
    rw [normalizedLaw_gaussian hn 2, ciSup_const]
    apply (div_lt_iff₀ (Real.sqrt_pos.2 hnR)).2
    rw [mul_comm (D _ _) (Real.sqrt n)]
    exact mul_lt_mul_of_pos_right (Real.lt_sqrt_of_sq_lt hnC) (hD _ _ hne)
