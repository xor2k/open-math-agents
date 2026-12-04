import OMAStatements.S_mo_76857
open OMA.S_mo_76857
open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_76857.main := by
  classical
  intro V inst G x y p hp N hN ε hε
  let A := Sym2 V → Bool
  let ν : Measure A := deletionLaw p hp
  let μ : Measure (Fin N → A) := Measure.pi (fun _ : Fin N => ν)
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let f : A → ℝ := fun a => hit (retained G a) x y
  let X : Fin N → (Fin N → A) → ℝ := fun i ω => f (ω i)
  let S : (Fin N → A) → ℝ := ∑ i, X i
  let T : (Fin N → A) → ℝ := fun ω => (N : ℝ)⁻¹ * S ω
  let m : ℝ := ∫ a, f a ∂ν
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : Measurable f := Measurable.of_discrete
  have hf01 (a : A) : f a = 0 ∨ f a = 1 := by
    change hit (retained G a) x y = 0 ∨ hit (retained G a) x y = 1
    unfold hit
    split <;> simp
  have hfp : MemLp f 2 ν := by
    refine (memLp_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun a => by rcases hf01 a with h | h <;> simp [h]
  have hev (i : Fin N) : MeasurePreserving (Function.eval i) μ ν :=
    measurePreserving_eval (fun _ : Fin N => ν) i
  have hXp (i : Fin N) : MemLp (X i) 2 μ :=
    hfp.comp_measurePreserving (hev i)
  have hind : iIndepFun X μ :=
    iIndepFun_pi (fun _ : Fin N => hf.aemeasurable)
  have hint (i : Fin N) : ∫ ω, X i ω ∂μ = m := by
    have H := integral_map (μ := μ) (hev i).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hev i).map_eq] at H
    exact H.symm
  have hvar (i : Fin N) : Var[X i; μ] = Var[f; ν] := by
    have H := variance_map (μ := μ) (X := f) hf.aemeasurable (hev i).measurable.aemeasurable
    rw [(hev i).map_eq] at H
    exact H.symm
  have hvf : Var[f; ν] ≤ 1 / 4 := by
    rw [variance_eq_sub hfp]
    have hsq : (f ^ 2) = f := by
      funext a
      change f a ^ 2 = f a
      rcases hf01 a with h | h <;> simp [h]
    rw [hsq]
    change m - m ^ 2 ≤ 1 / 4
    nlinarith [sq_nonneg (m - 1 / 2)]
  have hS : ∀ ω, S ω = ∑ i, X i ω := fun ω => Finset.sum_apply ω _ _
  have hSp : MemLp S 2 μ := by
    simpa only [show S = (fun ω => ∑ i, X i ω) from funext hS] using
      (memLp_finsetSum Finset.univ (fun i _ => hXp i))
  have hTp : MemLp T 2 μ := hSp.const_mul _
  have hmean : ∫ ω, T ω ∂μ = m := by
    change ∫ ω, (N : ℝ)⁻¹ * S ω ∂μ = m
    rw [integral_const_mul]
    simp only [hS]
    rw [integral_finsetSum _ (fun i _ => (hXp i).integrable (by norm_num)), Finset.sum_congr rfl (fun i _ => hint i)]
    simp [Fintype.card_fin, nsmul_eq_mul, hn.ne']
  have hvS : Var[S; μ] = (N : ℝ) * Var[f; ν] := by
    change Var[∑ i, X i; μ] = _
    rw [variance_sum hXp]
    have hcov (i : Fin N) : ∑ j, cov[X i, X j; μ] = Var[f; ν] := by
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hXp i).aemeasurable, hvar]
      · intro j hj hji
        exact (hind.indepFun hji.symm).covariance_eq_zero (hXp i) (hXp j)
      · simp
    rw [Finset.sum_congr rfl (fun i _ => hcov i)]
    simp [Fintype.card_fin, nsmul_eq_mul]
  have hvT : Var[T; μ] = Var[f; ν] / (N : ℝ) := by
    change Var[fun ω => (N : ℝ)⁻¹ * S ω; μ] = _
    rw [variance_const_mul, hvS]
    field_simp [hn.ne']
  have hb := meas_ge_le_variance_div_sq hTp hε
  rw [hmean, hvT] at hb
  change μ {ω | ε ≤ |(∑ i, X i ω) / (N : ℝ) - m|} ≤ _
  simp only [← hS, div_eq_mul_inv, mul_comm (S _) ((N : ℝ)⁻¹)]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    Var[f; ν] / (N : ℝ) / ε ^ 2 ≤ (1 / 4) / (N : ℝ) / ε ^ 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvf hn.le) (sq_nonneg ε)
    _ = 1 / (4 * (N : ℝ) * ε ^ 2) := by ring
