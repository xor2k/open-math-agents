import OMAStatements.S_mo_409564

/-!
Proof of the rank-one obstruction for the entrywise Gram square:
1. Exact Gaussian moments `0, 1, 0, 3` are obtained by differentiating the moment-generating
   function of `gaussianReal 0 1` at zero, and extended to finite products via Fubini's theorem.
2. Convergence in probability of the quadratic forms `Q` and `R = Q^{\circ 2}` at the first
   coordinate vector and the normalized all-ones vector (with limits `1, 1, 1, 3`) follows from
   second- and fourth-moment Chebyshev bounds, plus an `L^1` estimate for the diagonal of `R`.
3. For any `a, b : ℝ`, either `|1 - (a + b)| ≥ 1` or `|3 - (a + b)| ≥ 1`, so evaluating at the
   corresponding unit test vector forces the quadratic-form error above `1/2` with probability
   tending to `1`.
-/

namespace MO409564Proof

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_409564
open scoped BigOperators Topology

local instance matrixMeasurable (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

noncomputable abbrev stdGauss : Measure ℝ := gaussianReal 0 1

noncomputable def rowLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => stdGauss

instance instProbStdGauss : IsProbabilityMeasure stdGauss := by
  unfold stdGauss
  infer_instance

instance instProbRowLaw (d : ℕ) : IsProbabilityMeasure (rowLaw d) := by
  unfold rowLaw
  infer_instance

instance instProbSampleLaw (d : ℕ) : IsProbabilityMeasure (sampleLaw d) := by
  unfold sampleLaw
  change IsProbabilityMeasure (Measure.pi fun _ : Rows d => rowLaw d)
  infer_instance

lemma integrable_pow_stdGauss (k : ℕ) : Integrable (fun x : ℝ => x ^ k) stdGauss := by
  have hmem : MemLp (id : ℝ → ℝ) (k : ℕ) stdGauss := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (k : NNReal))
  have hnorm : Integrable (fun x : ℝ => ‖x‖ ^ k) stdGauss := hmem.integrable_norm_pow'
  refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [Real.norm_eq_abs]

lemma hasDerivAt_poly_exp (p p' : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (p' t) t) (t : ℝ) :
    HasDerivAt (fun s => p s * Real.exp (s ^ 2 / 2))
      ((p' t + t * p t) * Real.exp (t ^ 2 / 2)) t := by
  have hexp : HasDerivAt (fun s => Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      simpa [mul_comm] using h2
    simpa [mul_comm] using h1.exp
  have hm := (hp t).mul hexp
  refine hm.congr_deriv ?_
  ring

lemma stdGauss_moment_zero : ∫ x : ℝ, x ^ 0 ∂stdGauss = 1 := by
  simp

lemma stdGauss_moment_one : ∫ x : ℝ, x ^ 1 ∂stdGauss = 0 := by
  simp [stdGauss]

lemma stdGauss_moment_two : ∫ x : ℝ, x ^ 2 ∂stdGauss = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa [stdGauss_moment_one] using hv

lemma stdGauss_moment_three : ∫ x : ℝ, x ^ 3 ∂stdGauss = 0 := by
  have hneg : stdGauss.map (fun x : ℝ => -x) = stdGauss := by
    simpa [stdGauss] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
  have h : ∫ x : ℝ, x ^ 3 ∂stdGauss = ∫ x : ℝ, (-x) ^ 3 ∂stdGauss := by
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ x : ℝ, (-x) ^ 3 ∂stdGauss = - ∫ x : ℝ, x ^ 3 ∂stdGauss := by
    have hfun : (fun x : ℝ => (-x) ^ 3) = fun x => -(x ^ 3) := by funext x; ring
    rw [hfun, integral_neg]
  linarith

lemma stdGauss_moment_four : ∫ x : ℝ, x ^ 4 ∂stdGauss = 3 := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) stdGauss) := by
    simp [stdGauss]
  have hm := iteratedDeriv_mgf_zero hmem 4
  have hmgf : mgf (fun x : ℝ => x) stdGauss = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
    ext t
    simpa [stdGauss] using congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) t
  have h1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
    ext t
    have hd : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := fun s => hasDerivAt_const s 1
    have h := (hasDerivAt_poly_exp _ _ hd t).deriv
    simp only [one_mul, zero_add, mul_one] at h
    exact h
  have h2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    ext t
    have h := (hasDerivAt_poly_exp (fun s => s) (fun _ => 1) hasDerivAt_id t).deriv
    convert h using 1
    ring
  have h3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hd : ∀ s, HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := fun s =>
      ((hasDerivAt_pow 2 s).const_add (1 : ℝ)).congr_deriv (by ring)
    have h := (hasDerivAt_poly_exp _ _ hd t).deriv
    convert h using 1
    ring
  have h4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hd : ∀ s, HasDerivAt (fun u : ℝ => 3 * u + u ^ 3) (3 + 3 * s ^ 2) s := fun s =>
      (((hasDerivAt_id s).const_mul (3 : ℝ)).fun_add (hasDerivAt_pow 3 s)).congr_deriv (by ring)
    have h := (hasDerivAt_poly_exp _ _ hd t).deriv
    convert h using 1
    ring
  have hid : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 = 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1, h2, h3, h4]
    simp
  rw [hmgf, hid] at hm
  exact hm.symm

noncomputable def gMom : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | _ => 0

lemma stdGauss_integral_pow_le4 {k : ℕ} (hk : k ≤ 4) :
    ∫ x : ℝ, x ^ k ∂stdGauss = gMom k := by
  interval_cases k
  · simp [gMom]
  · simp [gMom]
  · simp [gMom, stdGauss_moment_two]
  · simp [gMom, stdGauss_moment_three]
  · simp [gMom, stdGauss_moment_four]

lemma row_integral_prod_pow {d : ℕ} (e : Fin d → ℕ) :
    ∫ x : Fin d → ℝ, (∏ k : Fin d, (x k) ^ (e k)) ∂rowLaw d =
      ∏ k : Fin d, ∫ t : ℝ, t ^ (e k) ∂stdGauss :=
  integral_fintype_prod_eq_prod (μ := fun _ : Fin d => stdGauss)
    (fun k (t : ℝ) => t ^ (e k))

lemma sample_integral_prod_pow {d : ℕ} (e : Rows d → Fin d → ℕ) :
    ∫ X : Samples d, (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k)) ∂sampleLaw d =
      ∏ i : Rows d, ∏ k : Fin d, ∫ t : ℝ, t ^ (e i k) ∂stdGauss := by
  have h1 : ∫ X : Samples d, (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k)) ∂sampleLaw d =
      ∏ i : Rows d, ∫ x : Fin d → ℝ, (∏ k : Fin d, (x k) ^ (e i k)) ∂rowLaw d := by
    change ∫ X : Rows d → Fin d → ℝ,
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k))
        ∂(Measure.pi fun _ : Rows d => rowLaw d) = _
    exact integral_fintype_prod_eq_prod (μ := fun _ : Rows d => rowLaw d)
      (fun i (x : Fin d → ℝ) => ∏ k : Fin d, (x k) ^ (e i k))
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => row_integral_prod_pow (e i)

lemma integrable_sample_prod_pow {d : ℕ} (e : Rows d → Fin d → ℕ) :
    Integrable (fun X : Samples d => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k))
      (sampleLaw d) := by
  change Integrable (fun X : Rows d → Fin d → ℝ => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k))
    (Measure.pi fun _ : Rows d => rowLaw d)
  refine Integrable.fintype_prod (𝕜 := ℝ) (f := fun i (x : Fin d → ℝ) => ∏ k : Fin d, (x k) ^ (e i k))
    (μ := fun _ : Rows d => rowLaw d) fun i => ?_
  exact Integrable.fintype_prod (𝕜 := ℝ) (f := fun k (t : ℝ) => t ^ (e i k))
    (μ := fun _ : Fin d => stdGauss) fun k => integrable_pow_stdGauss (e i k)

lemma integrable_sample_entry4 {d : ℕ} (i₁ i₂ i₃ i₄ : Rows d) (k₁ k₂ k₃ k₄ : Fin d) :
    Integrable (fun X : Samples d => X i₁ k₁ * X i₂ k₂ * X i₃ k₃ * X i₄ k₄)
      (sampleLaw d) := by
  let e : Rows d → Fin d → ℕ := fun i k =>
    (if (i, k) = (i₁, k₁) then 1 else 0) + (if (i, k) = (i₂, k₂) then 1 else 0) +
    (if (i, k) = (i₃, k₃) then 1 else 0) + (if (i, k) = (i₄, k₄) then 1 else 0)
  have hfun : (fun X : Samples d => X i₁ k₁ * X i₂ k₂ * X i₃ k₃ * X i₄ k₄) =
      fun X => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k) := by
    funext X
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hsingle : ∀ (i₀ : Rows d) (k₀ : Fin d),
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (if (i, k) = (i₀, k₀) then 1 else 0)) =
          X i₀ k₀ := by
      intro i₀ k₀
      rw [Finset.prod_eq_single i₀]
      · rw [Finset.prod_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      · intro i _ hi
        refine Finset.prod_eq_one fun k _ => ?_
        simp [hi]
      · simp
    rw [hsingle i₁ k₁, hsingle i₂ k₂, hsingle i₃ k₃, hsingle i₄ k₄]
  rw [hfun]
  exact integrable_sample_prod_pow e

lemma integrable_sample_entry2 {d : ℕ} (i₁ i₂ : Rows d) (k₁ k₂ : Fin d) :
    Integrable (fun X : Samples d => X i₁ k₁ * X i₂ k₂) (sampleLaw d) := by
  let e : Rows d → Fin d → ℕ := fun i k =>
    (if (i, k) = (i₁, k₁) then 1 else 0) + (if (i, k) = (i₂, k₂) then 1 else 0)
  have hfun : (fun X : Samples d => X i₁ k₁ * X i₂ k₂) =
      fun X => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k) := by
    funext X
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hsingle : ∀ (i₀ : Rows d) (k₀ : Fin d),
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (if (i, k) = (i₀, k₀) then 1 else 0)) =
          X i₀ k₀ := by
      intro i₀ k₀
      rw [Finset.prod_eq_single i₀]
      · rw [Finset.prod_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      · intro i _ hi
        refine Finset.prod_eq_one fun k _ => ?_
        simp [hi]
      · simp
    rw [hsingle i₁ k₁, hsingle i₂ k₂]
  rw [hfun]
  exact integrable_sample_prod_pow e

lemma sample_integral_entry2 {d : ℕ} (p₁ p₂ : Rows d × Fin d) :
    ∫ X : Samples d, X p₁.1 p₁.2 * X p₂.1 p₂.2 ∂sampleLaw d =
      if p₁ = p₂ then 1 else 0 := by
  let e : Rows d → Fin d → ℕ := fun i k =>
    (if (i, k) = p₁ then 1 else 0) + (if (i, k) = p₂ then 1 else 0)
  have hfun : (fun X : Samples d => X p₁.1 p₁.2 * X p₂.1 p₂.2) =
      fun X => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k) := by
    funext X
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hsingle : ∀ (p : Rows d × Fin d),
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (if (i, k) = p then 1 else 0)) = X p.1 p.2 := by
      intro p
      rw [Finset.prod_eq_single p.1]
      · rw [Finset.prod_eq_single p.2]
        · simp
        · intro k _ hk; simp [Prod.ext_iff, hk]
        · simp
      · intro i _ hi
        refine Finset.prod_eq_one fun k _ => ?_
        simp [Prod.ext_iff, hi]
      · simp
    rw [hsingle p₁, hsingle p₂]
  rw [hfun, sample_integral_prod_pow]
  have hmom : ∀ i k, ∫ t : ℝ, t ^ (e i k) ∂stdGauss = gMom (e i k) := fun i k =>
    stdGauss_integral_pow_le4 (by simp only [e]; split_ifs <;> omega)
  simp_rw [hmom]
  by_cases h : p₁ = p₂
  · subst h
    rw [if_pos rfl]
    rw [Finset.prod_eq_single p₁.1]
    · rw [Finset.prod_eq_single p₁.2]
      · simp [e, gMom]
      · intro k _ hk; simp [e, Prod.ext_iff, hk, gMom]
      · simp
    · intro i _ hi
      refine Finset.prod_eq_one fun k _ => ?_
      simp [e, Prod.ext_iff, hi, gMom]
    · simp
  · rw [if_neg h]
    refine Finset.prod_eq_zero (Finset.mem_univ p₁.1) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ p₁.2) ?_
    have hne : p₁ ≠ p₂ := h
    simp [e, hne, gMom]

lemma prod_gMom_eq_zero_of_one {α : Type*} [Fintype α] {e : α → ℕ} (p : α)
    (hp : e p = 1) : (∏ a : α, gMom (e a)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  simp [hp, gMom]

lemma prod_gMom_two_pair {α : Type*} [Fintype α] [DecidableEq α] {e : α → ℕ} {a b : α}
    (hab : a ≠ b) (ha : e a = 2) (hb : e b = 2) (hother : ∀ c, c ≠ a → c ≠ b → e c = 0) :
    (∏ c : α, gMom (e c)) = 1 := by
  have hsub : ({a, b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hab]
    simp [ha, hb, gMom]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [hother c hc.1 hc.2, gMom]

lemma prod_gMom_four_single {α : Type*} [Fintype α] [DecidableEq α] {e : α → ℕ} (a : α)
    (ha : e a = 4) (hother : ∀ c, c ≠ a → e c = 0) :
    (∏ c : α, gMom (e c)) = 3 := by
  rw [Finset.prod_eq_single a]
  · simp [ha, gMom]
  · intro c _ hc
    simp [hother c hc, gMom]
  · simp

lemma prod_gMom_four_eval {α : Type*} [Fintype α] [DecidableEq α] (p₁ p₂ p₃ p₄ : α) :
    (∏ c : α, gMom ((if c = p₁ then 1 else 0) + (if c = p₂ then 1 else 0) +
      (if c = p₃ then 1 else 0) + (if c = p₄ then 1 else 0))) =
      if p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₄ then 3
      else if (p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃) ∨ (p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂) ∨
          (p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂) then 1
      else 0 := by
  let e : α → ℕ := fun c =>
    (if c = p₁ then 1 else 0) + (if c = p₂ then 1 else 0) +
    (if c = p₃ then 1 else 0) + (if c = p₄ then 1 else 0)
  change (∏ c : α, gMom (e c)) = _
  by_cases h12 : p₁ = p₂
  · subst h12
    by_cases h13 : p₁ = p₃
    · subst h13
      by_cases h14 : p₁ = p₄
      · subst h14
        simp only [and_self, ↓reduceIte]
        exact prod_gMom_four_single p₁ (by simp [e]) (fun c hc => by simp [e, hc])
      · simp only [h14, and_false, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_self]
        exact prod_gMom_eq_zero_of_one p₄ (by simp [e, Ne.symm h14])
    · by_cases h34 : p₃ = p₄
      · subst h34
        simp only [h13, false_and, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          true_or]
        exact prod_gMom_two_pair h13 (by simp [e, h13]) (by simp [e, Ne.symm h13])
          (fun c hc1 hc3 => by simp [e, hc1, hc3])
      · have hcond : ¬ (p₁ = p₁ ∧ p₁ = p₃ ∧ p₁ = p₄) ∧
            ¬ ((p₁ = p₁ ∧ p₃ = p₄ ∧ p₁ ≠ p₃) ∨ (p₁ = p₃ ∧ p₁ = p₄ ∧ p₁ ≠ p₁) ∨
              (p₁ = p₄ ∧ p₁ = p₃ ∧ p₁ ≠ p₁)) := by
          simp [h13, h34]
        rw [if_neg hcond.1, if_neg hcond.2]
        exact prod_gMom_eq_zero_of_one p₃ (by simp [e, Ne.symm h13, h34])
  · by_cases h13 : p₁ = p₃
    · subst h13
      by_cases h14 : p₁ = p₄
      · subst h14
        simp [h12, Ne.symm h12]
        exact prod_gMom_eq_zero_of_one (e := e) p₂ (by simp [e, Ne.symm h12])
      · by_cases h24 : p₂ = p₄
        · subst h24
          simp only [h12, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            or_true, true_or]
          exact prod_gMom_two_pair h12 (by simp [e, h12]) (by simp [e, Ne.symm h12])
            (fun c hc1 hc2 => by simp [e, hc1, hc2])
        · have hcond : ¬ (p₁ = p₂ ∧ p₁ = p₁ ∧ p₁ = p₄) ∧
              ¬ ((p₁ = p₂ ∧ p₁ = p₄ ∧ p₁ ≠ p₁) ∨ (p₁ = p₁ ∧ p₂ = p₄ ∧ p₁ ≠ p₂) ∨
                (p₁ = p₄ ∧ p₂ = p₁ ∧ p₁ ≠ p₂)) := by
            simp [h12, h14, h24]
          rw [if_neg hcond.1, if_neg hcond.2]
          exact prod_gMom_eq_zero_of_one p₄ (by simp [e, Ne.symm h14, Ne.symm h24])
    · by_cases h14 : p₁ = p₄
      · subst h14
        by_cases h23 : p₂ = p₃
        · subst h23
          simp only [h12, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self, or_true]
          exact prod_gMom_two_pair h12 (by simp [e, h12]) (by simp [e, Ne.symm h12])
            (fun c hc1 hc2 => by simp [e, hc1, hc2])
        · have hcond : ¬ (p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₁) ∧
              ¬ ((p₁ = p₂ ∧ p₃ = p₁ ∧ p₁ ≠ p₃) ∨ (p₁ = p₃ ∧ p₂ = p₁ ∧ p₁ ≠ p₂) ∨
                (p₁ = p₁ ∧ p₂ = p₃ ∧ p₁ ≠ p₂)) := by
            simp [h12, h13, h23]
          rw [if_neg hcond.1, if_neg hcond.2]
          exact prod_gMom_eq_zero_of_one p₃ (by simp [e, Ne.symm h13, Ne.symm h23])
      · have hcond : ¬ (p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₄) ∧
            ¬ ((p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃) ∨ (p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂) ∨
              (p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂)) := by
          simp [h12, h13, h14]
        rw [if_neg hcond.1, if_neg hcond.2]
        exact prod_gMom_eq_zero_of_one p₁ (by simp [e, h12, h13, h14])

lemma row_integral_entry2 {d : ℕ} (k₁ k₂ : Fin d) :
    ∫ x : Fin d → ℝ, x k₁ * x k₂ ∂rowLaw d = if k₁ = k₂ then 1 else 0 := by
  let e : Fin d → ℕ := fun k => (if k = k₁ then 1 else 0) + (if k = k₂ then 1 else 0)
  have hfun : (fun x : Fin d → ℝ => x k₁ * x k₂) =
      fun x => ∏ k : Fin d, (x k) ^ (e k) := by
    funext x
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hs : ∀ k₀ : Fin d, (∏ k : Fin d, (x k) ^ (if k = k₀ then 1 else 0)) = x k₀ := by
      intro k₀
      rw [Finset.prod_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [hs k₁, hs k₂]
  rw [hfun, row_integral_prod_pow]
  have hmom : ∀ k, ∫ t : ℝ, t ^ (e k) ∂stdGauss = gMom (e k) := fun k =>
    stdGauss_integral_pow_le4 (by simp only [e]; split_ifs <;> omega)
  simp_rw [hmom]
  by_cases h : k₁ = k₂
  · subst h
    rw [if_pos rfl, Finset.prod_eq_single k₁]
    · simp [e, gMom]
    · intro k _ hk; simp [e, hk, gMom]
    · simp
  · rw [if_neg h]
    exact prod_gMom_eq_zero_of_one k₁ (by simp [e, h])

lemma row_integral_entry4 {d : ℕ} (k₁ k₂ k₃ k₄ : Fin d) :
    ∫ x : Fin d → ℝ, x k₁ * x k₂ * x k₃ * x k₄ ∂rowLaw d =
      if k₁ = k₂ ∧ k₁ = k₃ ∧ k₁ = k₄ then 3
      else if (k₁ = k₂ ∧ k₃ = k₄ ∧ k₁ ≠ k₃) ∨ (k₁ = k₃ ∧ k₂ = k₄ ∧ k₁ ≠ k₂) ∨
          (k₁ = k₄ ∧ k₂ = k₃ ∧ k₁ ≠ k₂) then 1
      else 0 := by
  let e : Fin d → ℕ := fun k =>
    (if k = k₁ then 1 else 0) + (if k = k₂ then 1 else 0) +
    (if k = k₃ then 1 else 0) + (if k = k₄ then 1 else 0)
  have hfun : (fun x : Fin d → ℝ => x k₁ * x k₂ * x k₃ * x k₄) =
      fun x => ∏ k : Fin d, (x k) ^ (e k) := by
    funext x
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hs : ∀ k₀ : Fin d, (∏ k : Fin d, (x k) ^ (if k = k₀ then 1 else 0)) = x k₀ := by
      intro k₀
      rw [Finset.prod_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [hs k₁, hs k₂, hs k₃, hs k₄]
  rw [hfun, row_integral_prod_pow]
  have hmom : ∀ k, ∫ t : ℝ, t ^ (e k) ∂stdGauss = gMom (e k) := fun k =>
    stdGauss_integral_pow_le4 (by simp only [e]; split_ifs <;> omega)
  simp_rw [hmom]
  exact prod_gMom_four_eval k₁ k₂ k₃ k₄

lemma sample_integral_entry4 {d : ℕ} (p₁ p₂ p₃ p₄ : Rows d × Fin d) :
    ∫ X : Samples d, X p₁.1 p₁.2 * X p₂.1 p₂.2 * X p₃.1 p₃.2 * X p₄.1 p₄.2 ∂sampleLaw d =
      if p₁ = p₂ ∧ p₁ = p₃ ∧ p₁ = p₄ then 3
      else if (p₁ = p₂ ∧ p₃ = p₄ ∧ p₁ ≠ p₃) ∨ (p₁ = p₃ ∧ p₂ = p₄ ∧ p₁ ≠ p₂) ∨
          (p₁ = p₄ ∧ p₂ = p₃ ∧ p₁ ≠ p₂) then 1
      else 0 := by
  let e : Rows d → Fin d → ℕ := fun i k =>
    (if (i, k) = p₁ then 1 else 0) + (if (i, k) = p₂ then 1 else 0) +
    (if (i, k) = p₃ then 1 else 0) + (if (i, k) = p₄ then 1 else 0)
  have hfun : (fun X : Samples d => X p₁.1 p₁.2 * X p₂.1 p₂.2 * X p₃.1 p₃.2 * X p₄.1 p₄.2) =
      fun X => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k) := by
    funext X
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hs : ∀ p : Rows d × Fin d,
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (if (i, k) = p then 1 else 0)) = X p.1 p.2 := by
      intro p
      rw [Finset.prod_eq_single p.1]
      · rw [Finset.prod_eq_single p.2]
        · simp
        · intro k _ hk; simp [Prod.ext_iff, hk]
        · simp
      · intro i _ hi
        refine Finset.prod_eq_one fun k _ => ?_
        simp [Prod.ext_iff, hi]
      · simp
    rw [hs p₁, hs p₂, hs p₃, hs p₄]
  rw [hfun, sample_integral_prod_pow]
  have hmom : ∀ i k, ∫ t : ℝ, t ^ (e i k) ∂stdGauss = gMom (e i k) := fun i k =>
    stdGauss_integral_pow_le4 (by simp only [e]; split_ifs <;> omega)
  simp_rw [hmom]
  rw [← Fintype.prod_prod_type']
  exact prod_gMom_four_eval p₁ p₂ p₃ p₄

lemma sample_integral_row2 {d : ℕ} {r₁ r₂ : Rows d} (hr : r₁ ≠ r₂)
    (f₁ f₂ : (Fin d → ℝ) → ℝ) :
    ∫ X : Samples d, f₁ (X r₁) * f₂ (X r₂) ∂sampleLaw d =
      (∫ x : Fin d → ℝ, f₁ x ∂rowLaw d) * (∫ x : Fin d → ℝ, f₂ x ∂rowLaw d) := by
  let F : Rows d → (Fin d → ℝ) → ℝ := fun r x =>
    if r = r₁ then f₁ x else if r = r₂ then f₂ x else 1
  have hfun : (fun X : Samples d => f₁ (X r₁) * f₂ (X r₂)) =
      fun X => ∏ r : Rows d, F r (X r) := by
    funext X
    have hsub : ({r₁, r₂} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hr]
      simp [F, hr.symm]
    · intro r _ hrn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
      simp [F, hrn.1, hrn.2]
  rw [hfun]
  have hpi : ∫ X : Samples d, (∏ r : Rows d, F r (X r)) ∂sampleLaw d =
      ∏ r : Rows d, ∫ x : Fin d → ℝ, F r x ∂rowLaw d := by
    change ∫ X : Rows d → Fin d → ℝ, (∏ r : Rows d, F r (X r))
        ∂(Measure.pi fun _ : Rows d => rowLaw d) = _
    exact integral_fintype_prod_eq_prod (μ := fun _ : Rows d => rowLaw d) F
  rw [hpi]
  have hsub : ({r₁, r₂} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hr]
    simp [F, hr.symm]
  · intro r _ hrn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
    simp [F, hrn.1, hrn.2]

lemma sample_integral_row3 {d : ℕ} {r₁ r₂ r₃ : Rows d}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (f₁ f₂ f₃ : (Fin d → ℝ) → ℝ) :
    ∫ X : Samples d, f₁ (X r₁) * f₂ (X r₂) * f₃ (X r₃) ∂sampleLaw d =
      (∫ x : Fin d → ℝ, f₁ x ∂rowLaw d) * (∫ x : Fin d → ℝ, f₂ x ∂rowLaw d) *
        (∫ x : Fin d → ℝ, f₃ x ∂rowLaw d) := by
  let F : Rows d → (Fin d → ℝ) → ℝ := fun r x =>
    if r = r₁ then f₁ x else if r = r₂ then f₂ x else if r = r₃ then f₃ x else 1
  have hfun : (fun X : Samples d => f₁ (X r₁) * f₂ (X r₂) * f₃ (X r₃)) =
      fun X => ∏ r : Rows d, F r (X r) := by
    funext X
    have hsub : ({r₁, r₂, r₃} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
      simp [F, h12.symm, h13.symm, h23.symm, mul_assoc]
    · intro r _ hrn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
      simp [F, hrn.1, hrn.2.1, hrn.2.2]
  rw [hfun]
  have hpi : ∫ X : Samples d, (∏ r : Rows d, F r (X r)) ∂sampleLaw d =
      ∏ r : Rows d, ∫ x : Fin d → ℝ, F r x ∂rowLaw d := by
    change ∫ X : Rows d → Fin d → ℝ, (∏ r : Rows d, F r (X r))
        ∂(Measure.pi fun _ : Rows d => rowLaw d) = _
    exact integral_fintype_prod_eq_prod (μ := fun _ : Rows d => rowLaw d) F
  rw [hpi]
  have hsub : ({r₁, r₂, r₃} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
    simp [F, h12.symm, h13.symm, h23.symm, mul_assoc]
  · intro r _ hrn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
    simp [F, hrn.1, hrn.2.1, hrn.2.2]

lemma sample_integral_row4 {d : ℕ} {r₁ r₂ r₃ r₄ : Rows d}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h24 : r₂ ≠ r₄) (h34 : r₃ ≠ r₄)
    (f₁ f₂ f₃ f₄ : (Fin d → ℝ) → ℝ) :
    ∫ X : Samples d, f₁ (X r₁) * f₂ (X r₂) * f₃ (X r₃) * f₄ (X r₄) ∂sampleLaw d =
      (∫ x : Fin d → ℝ, f₁ x ∂rowLaw d) * (∫ x : Fin d → ℝ, f₂ x ∂rowLaw d) *
        (∫ x : Fin d → ℝ, f₃ x ∂rowLaw d) * (∫ x : Fin d → ℝ, f₄ x ∂rowLaw d) := by
  let F : Rows d → (Fin d → ℝ) → ℝ := fun r x =>
    if r = r₁ then f₁ x else if r = r₂ then f₂ x else
    if r = r₃ then f₃ x else if r = r₄ then f₄ x else 1
  have hfun : (fun X : Samples d => f₁ (X r₁) * f₂ (X r₂) * f₃ (X r₃) * f₄ (X r₄)) =
      fun X => ∏ r : Rows d, F r (X r) := by
    funext X
    have hsub : ({r₁, r₂, r₃, r₄} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_insert (by simp [h12, h13, h14]),
        Finset.prod_insert (by simp [h23, h24]), Finset.prod_pair h34]
      simp [F, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm, mul_assoc]
    · intro r _ hrn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
      simp [F, hrn.1, hrn.2.1, hrn.2.2.1, hrn.2.2.2]
  rw [hfun]
  have hpi : ∫ X : Samples d, (∏ r : Rows d, F r (X r)) ∂sampleLaw d =
      ∏ r : Rows d, ∫ x : Fin d → ℝ, F r x ∂rowLaw d := by
    change ∫ X : Rows d → Fin d → ℝ, (∏ r : Rows d, F r (X r))
        ∂(Measure.pi fun _ : Rows d => rowLaw d) = _
    exact integral_fintype_prod_eq_prod (μ := fun _ : Rows d => rowLaw d) F
  rw [hpi]
  have hsub : ({r₁, r₂, r₃, r₄} : Finset (Rows d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_insert (by simp [h12, h13, h14]),
      Finset.prod_insert (by simp [h23, h24]), Finset.prod_pair h34]
    simp [F, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm, mul_assoc]
  · intro r _ hrn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
    simp [F, hrn.1, hrn.2.1, hrn.2.2.1, hrn.2.2.2]

lemma tendsto_prob_of_L1 {f : ∀ d, Samples d → ℝ} {L : ℝ} {B : ℕ → ℝ}
    (hInt : ∀ᶠ d in atTop, Integrable (fun X => |f d X - L|) (sampleLaw d))
    (hBound : ∀ᶠ d in atTop, ∫ X, |f d X - L| ∂sampleLaw d ≤ B d)
    (hB : Tendsto B atTop (𝓝 0)) :
    ConvergesInProbability f L := by
  intro ε hε
  have hle : ∀ᶠ d in atTop, ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤ B d / ε := by
    filter_upwards [hInt, hBound] with d hdI hdB
    have hsub : {X | ε < |f d X - L|} ⊆ {X | ε ≤ |f d X - L|} :=
      Set.ofPred_subset_ofPred.mpr fun _ => le_of_lt
    have hm : ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤
        ((sampleLaw d) {X | ε ≤ |f d X - L|}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdI ε
    rw [← measureReal_def] at hm ⊢
    have hdiv : (sampleLaw d).real {X | ε ≤ |f d X - L|} ≤
        (∫ X, |f d X - L| ∂sampleLaw d) / ε := (le_div_iff₀' hε).mpr hmk
    exact hm.trans (hdiv.trans (div_le_div_of_nonneg_right hdB hε.le))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hB.div_const ε) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hle

lemma tendsto_prob_of_L2 {f : ∀ d, Samples d → ℝ} {L : ℝ} {B : ℕ → ℝ}
    (hInt : ∀ᶠ d in atTop, Integrable (fun X => (f d X - L) ^ 2) (sampleLaw d))
    (hBound : ∀ᶠ d in atTop, ∫ X, (f d X - L) ^ 2 ∂sampleLaw d ≤ B d)
    (hB : Tendsto B atTop (𝓝 0)) :
    ConvergesInProbability f L := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hle : ∀ᶠ d in atTop, ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤ B d / ε ^ 2 := by
    filter_upwards [hInt, hBound] with d hdI hdB
    have hsub : {X | ε < |f d X - L|} ⊆ {X | ε ^ 2 ≤ (f d X - L) ^ 2} := by
      intro X hX
      rw [Set.mem_ofPred_eq, ← sq_abs (f d X - L)]
      exact sq_le_sq' (by linarith [abs_nonneg (f d X - L)]) hX.le
    have hm : ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤
        ((sampleLaw d) {X | ε ^ 2 ≤ (f d X - L) ^ 2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hdI (ε ^ 2)
    rw [← measureReal_def] at hm ⊢
    have hdiv : (sampleLaw d).real {X | ε ^ 2 ≤ (f d X - L) ^ 2} ≤
        (∫ X, (f d X - L) ^ 2 ∂sampleLaw d) / ε ^ 2 := (le_div_iff₀' hε2).mpr hmk
    exact hm.trans (hdiv.trans (div_le_div_of_nonneg_right hdB hε2.le))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hB.div_const (ε ^ 2)) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hle

lemma convergesInProbability_add {f g : ∀ d, Samples d → ℝ} {L₁ L₂ : ℝ}
    (hf : ConvergesInProbability f L₁) (hg : ConvergesInProbability g L₂) :
    ConvergesInProbability (fun d X => f d X + g d X) (L₁ + L₂) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hle : ∀ d, ((sampleLaw d) {X | ε < |f d X + g d X - (L₁ + L₂)|}).toReal ≤
      ((sampleLaw d) {X | ε / 2 < |f d X - L₁|}).toReal +
      ((sampleLaw d) {X | ε / 2 < |g d X - L₂|}).toReal := by
    intro d
    have hsub : {X | ε < |f d X + g d X - (L₁ + L₂)|} ⊆
        {X | ε / 2 < |f d X - L₁|} ∪ {X | ε / 2 < |g d X - L₂|} := by
      intro X hX
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_contra hnot
      push Not at hnot
      have htri : |f d X + g d X - (L₁ + L₂)| ≤ |f d X - L₁| + |g d X - L₂| := by
        simpa [add_sub_add_comm] using abs_add_le (f d X - L₁) (g d X - L₂)
      linarith [hX.out]
    have hmu : (sampleLaw d) {X | ε < |f d X + g d X - (L₁ + L₂)|} ≤
        (sampleLaw d) {X | ε / 2 < |f d X - L₁|} +
        (sampleLaw d) {X | ε / 2 < |g d X - L₂|} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
    exact htoReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hf (ε / 2) hε2).add (hg (ε / 2) hε2))
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall hle)

lemma gram_symm {d : ℕ} (X : Samples d) (i j : Rows d) : gram X i j = gram X j i := by
  simp only [gram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma gram_apply {d : ℕ} (X : Samples d) (i j : Rows d) :
    gram X i j = (d : ℝ)⁻¹ * ∑ k : Fin d, X i k * X j k := by
  simp [gram, Matrix.mul_apply]

lemma integrable_sample_entry8 {d : ℕ}
    (i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Rows d) (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ : Fin d) :
    Integrable (fun X : Samples d =>
      (X i₁ k₁ * X i₂ k₂) * (X i₃ k₃ * X i₄ k₄) * (X i₅ k₅ * X i₆ k₆) * (X i₇ k₇ * X i₈ k₈))
      (sampleLaw d) := by
  let e : Rows d → Fin d → ℕ := fun i k =>
    (if (i, k) = (i₁, k₁) then 1 else 0) + (if (i, k) = (i₂, k₂) then 1 else 0) +
    (if (i, k) = (i₃, k₃) then 1 else 0) + (if (i, k) = (i₄, k₄) then 1 else 0) +
    (if (i, k) = (i₅, k₅) then 1 else 0) + (if (i, k) = (i₆, k₆) then 1 else 0) +
    (if (i, k) = (i₇, k₇) then 1 else 0) + (if (i, k) = (i₈, k₈) then 1 else 0)
  have hfun : (fun X : Samples d =>
      (X i₁ k₁ * X i₂ k₂) * (X i₃ k₃ * X i₄ k₄) * (X i₅ k₅ * X i₆ k₆) * (X i₇ k₇ * X i₈ k₈)) =
      fun X => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (e i k) := by
    funext X
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have hs : ∀ (i₀ : Rows d) (k₀ : Fin d),
        (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (if (i, k) = (i₀, k₀) then 1 else 0)) =
          X i₀ k₀ := by
      intro i₀ k₀
      rw [Finset.prod_eq_single i₀]
      · rw [Finset.prod_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      · intro i _ hi
        refine Finset.prod_eq_one fun k _ => ?_
        simp [hi]
      · simp
    rw [hs i₁ k₁, hs i₂ k₂, hs i₃ k₃, hs i₄ k₄, hs i₅ k₅, hs i₆ k₆, hs i₇ k₇, hs i₈ k₈]
    ring
  rw [hfun]
  exact integrable_sample_prod_pow e

lemma integrable_gram_sq_sub {d : ℕ} (i j : Rows d) :
    Integrable (fun X : Samples d => gram X i j) (sampleLaw d) := by
  simp_rw [gram_apply]
  exact (integrable_finsetSum _ fun k _ => integrable_sample_entry2 i j k k).const_mul _

lemma integrable_gram_sq {d : ℕ} (i j : Rows d) :
    Integrable (fun X : Samples d => (gram X i j) ^ 2) (sampleLaw d) := by
  have hfun : (fun X : Samples d => (gram X i j) ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        X i k₁ * X j k₁ * X i k₂ * X j k₂ := by
    funext X
    rw [gram_apply, mul_pow, sq (∑ k : Fin d, X i k * X j k), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hfun]
  refine (integrable_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_sample_entry4 i j i j k₁ k₁ k₂ k₂).const_mul _

lemma sum_sq_mul_sum_sq {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ k ∈ s, f k) ^ 2 * (∑ l ∈ s, g l) ^ 2 =
      ∑ k₁ ∈ s, ∑ k₂ ∈ s, ∑ l₁ ∈ s, ∑ l₂ ∈ s, (f k₁ * f k₂) * (g l₁ * g l₂) := by
  have hF : (∑ k ∈ s, f k) ^ 2 = ∑ k₁ ∈ s, ∑ k₂ ∈ s, f k₁ * f k₂ := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
  have hG : (∑ l ∈ s, g l) ^ 2 = ∑ l₁ ∈ s, ∑ l₂ ∈ s, g l₁ * g l₂ := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.mul_sum _ _ _
  rw [hF, hG, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.mul_sum]

lemma integrable_gram_sq_mul {d : ℕ} (i j i' j' : Rows d) :
    Integrable (fun X : Samples d => (gram X i j) ^ 2 * (gram X i' j') ^ 2) (sampleLaw d) := by
  have hfun : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i' j') ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 4 * ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂) * (X j k₁ * X j k₂) * (X i' l₁ * X i' l₂) * (X j' l₁ * X j' l₂) := by
    funext X
    simp only [gram_apply, mul_pow]
    have hmul : (d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j k) ^ 2 *
        ((d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i' k * X j' k) ^ 2) =
        (d : ℝ)⁻¹ ^ 4 * ((∑ k : Fin d, X i k * X j k) ^ 2 *
          (∑ l : Fin d, X i' l * X j' l) ^ 2) := by ring
    rw [hmul, sum_sq_mul_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  rw [hfun]
  refine (integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      integrable_sample_entry8 i i j j i' i' j' j' k₁ k₂ k₁ k₂ l₁ l₂ l₁ l₂).const_mul _

lemma diag_gram_integral {d : ℕ} (hd : 0 < d) (i : Rows d) :
    ∫ X : Samples d, gram X i i ∂sampleLaw d = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [gram_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => integrable_sample_entry2 i i k k)]
  have hterm : ∀ k : Fin d, ∫ X : Samples d, X i k * X i k ∂sampleLaw d = 1 := fun k => by
    simpa using sample_integral_entry2 (i, k) (i, k)
  simp_rw [hterm]
  simp [hd0]

lemma diag_gram_sq_integral {d : ℕ} (hd : 0 < d) (i : Rows d) :
    ∫ X : Samples d, (gram X i i) ^ 2 ∂sampleLaw d = 1 + 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfun : (fun X : Samples d => (gram X i i) ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        X i k₁ * X i k₁ * X i k₂ * X i k₂ := by
    funext X
    rw [gram_apply, mul_pow, sq (∑ k : Fin d, X i k * X i k), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_sample_entry4 i i i i k₁ k₁ k₂ k₂)]
  have hsum : (∑ k₁ : Fin d, ∫ X : Samples d,
      ∑ k₂ : Fin d, X i k₁ * X i k₁ * X i k₂ * X i k₂ ∂sampleLaw d) =
      (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
    have hinner : ∀ k₁ : Fin d, ∫ X : Samples d,
        ∑ k₂ : Fin d, X i k₁ * X i k₁ * X i k₂ * X i k₂ ∂sampleLaw d =
        ∑ k₂ : Fin d, ((1 : ℝ) + if k₁ = k₂ then 2 else 0) := by
      intro k₁
      rw [integral_finsetSum _ (fun k₂ _ => integrable_sample_entry4 i i i i k₁ k₁ k₂ k₂)]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [sample_integral_entry4 (i, k₁) (i, k₁) (i, k₂) (i, k₂)]
      by_cases h : k₁ = k₂
      · subst h; simp; norm_num
      · simp [Prod.ext_iff, h]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
    simp
    ring
  rw [hsum]
  field_simp

lemma diag_gram_L2 {d : ℕ} (hd : 0 < d) (i : Rows d) :
    Integrable (fun X : Samples d => (gram X i i - 1) ^ 2) (sampleLaw d) ∧
      ∫ X : Samples d, (gram X i i - 1) ^ 2 ∂sampleLaw d = 2 / (d : ℝ) := by
  have h1 := integrable_gram_sq i i
  have h2 := integrable_gram_sq_sub i i
  have hint : Integrable (fun X : Samples d => (gram X i i - 1) ^ 2) (sampleLaw d) := by
    have hfun : (fun X : Samples d => (gram X i i - 1) ^ 2) =
        fun X => (gram X i i) ^ 2 - 2 * gram X i i + 1 := by funext X; ring
    rw [hfun]
    exact (h1.sub (h2.const_mul 2)).add (integrable_const 1)
  refine ⟨hint, ?_⟩
  have hfun : (fun X : Samples d => (gram X i i - 1) ^ 2) =
      fun X => (gram X i i) ^ 2 - 2 * gram X i i + 1 := by funext X; ring
  rw [hfun, integral_add, integral_sub, integral_const_mul,
    diag_gram_sq_integral hd i, diag_gram_integral hd i]
  · simp; ring
  · exact h1
  · exact h2.const_mul 2
  · exact h1.sub (h2.const_mul 2)
  · exact integrable_const 1

lemma part1 : ConvergesInProbability (fun d X => quadratic (gram X) (first d)) 1 := by
  refine tendsto_prob_of_L2 (B := fun d => 2 / (d : ℝ)) ?_ ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    let z : Rows d := ⟨0, by omega⟩
    have hfun : (fun X : Samples d => (quadratic (gram X) (first d) - 1) ^ 2) =
        fun X => (gram X z z - 1) ^ 2 := by
      funext X
      have hq : quadratic (gram X) (first d) = gram X z z := by
        simp only [quadratic, first]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [z]
          · intro j _ hj
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hj0]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [hi0]
        · simp
      rw [hq]
    rw [hfun]
    exact (diag_gram_L2 hd z).1
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    let z : Rows d := ⟨0, by omega⟩
    have hfun : (fun X : Samples d => (quadratic (gram X) (first d) - 1) ^ 2) =
        fun X => (gram X z z - 1) ^ 2 := by
      funext X
      have hq : quadratic (gram X) (first d) = gram X z z := by
        simp only [quadratic, first]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [z]
          · intro j _ hj
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hj0]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [hi0]
        · simp
      rw [hq]
    rw [hfun, (diag_gram_L2 hd z).2]
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma quad_gram_uniform_eq {d : ℕ} (hd : 0 < d) (X : Samples d) :
    quadratic (gram X) (uniform d) =
      (2 * (d : ℝ) * (d : ℝ))⁻¹ * ∑ k : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
        X i₁ k * X i₂ k := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  simp only [quadratic, uniform]
  have hprod : (Real.sqrt (2 * (d : ℝ)))⁻¹ * (Real.sqrt (2 * (d : ℝ)))⁻¹ =
      (2 * (d : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
  calc ∑ i : Rows d, ∑ j : Rows d,
        (Real.sqrt (2 * (d : ℝ)))⁻¹ * gram X i j * (Real.sqrt (2 * (d : ℝ)))⁻¹
      = ∑ i : Rows d, ∑ j : Rows d,
          (2 * (d : ℝ))⁻¹ * ((d : ℝ)⁻¹ * ∑ k : Fin d, X i k * X j k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [gram_apply]
        calc (Real.sqrt (2 * (d : ℝ)))⁻¹ * ((d : ℝ)⁻¹ * ∑ k : Fin d, X i k * X j k) *
              (Real.sqrt (2 * (d : ℝ)))⁻¹
            = ((Real.sqrt (2 * (d : ℝ)))⁻¹ * (Real.sqrt (2 * (d : ℝ)))⁻¹) *
                ((d : ℝ)⁻¹ * ∑ k : Fin d, X i k * X j k) := by ring
          _ = _ := by rw [hprod]
    _ = (2 * (d : ℝ) * (d : ℝ))⁻¹ *
          ∑ i : Rows d, ∑ j : Rows d, ∑ k : Fin d, X i k * X j k := by
        simp_rw [← Finset.mul_sum]
        ring_nf
    _ = (2 * (d : ℝ) * (d : ℝ))⁻¹ *
          ∑ k : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d, X i₁ k * X i₂ k := by
        congr 1
        have hswap : ∀ i₁ : Rows d, (∑ i₂ : Rows d, ∑ k : Fin d, X i₁ k * X i₂ k) =
            ∑ k : Fin d, ∑ i₂ : Rows d, X i₁ k * X i₂ k := fun i₁ => Finset.sum_comm
        simp_rw [hswap]
        exact Finset.sum_comm

lemma part2 : ConvergesInProbability (fun d X => quadratic (gram X) (uniform d)) 1 := by
  refine tendsto_prob_of_L2 (B := fun d => 2 / (d : ℝ)) ?_ ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hfun : (fun X : Samples d => (quadratic (gram X) (uniform d) - 1) ^ 2) =
        fun X => (quadratic (gram X) (uniform d)) ^ 2 -
          2 * quadratic (gram X) (uniform d) + 1 := by funext X; ring
    rw [hfun]
    have hq1 : Integrable (fun X : Samples d => quadratic (gram X) (uniform d)) (sampleLaw d) := by
      simp_rw [quad_gram_uniform_eq hd]
      exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun i₂ _ => integrable_sample_entry2 i₁ i₂ k k).const_mul _
    have hq2 : Integrable (fun X : Samples d => (quadratic (gram X) (uniform d)) ^ 2)
        (sampleLaw d) := by
      have hsq : (fun X : Samples d => (quadratic (gram X) (uniform d)) ^ 2) =
          fun X => (2 * (d : ℝ) * (d : ℝ))⁻¹ ^ 2 *
            ∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
              ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
                X i₁ k₁ * X i₂ k₁ * X j₁ k₂ * X j₂ k₂ := by
        funext X
        rw [quad_gram_uniform_eq hd X, mul_pow,
          sq (∑ k : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d, X i₁ k * X i₂ k), Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
      rw [hsq]
      exact (integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun k₂ _ =>
        integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
        integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂).const_mul _
    exact (hq2.sub (hq1.const_mul 2)).add (integrable_const 1)
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq1_int : Integrable (fun X : Samples d => quadratic (gram X) (uniform d))
        (sampleLaw d) := by
      simp_rw [quad_gram_uniform_eq hd]
      exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun i₂ _ => integrable_sample_entry2 i₁ i₂ k k).const_mul _
    have hq2_fun : (fun X : Samples d => (quadratic (gram X) (uniform d)) ^ 2) =
        fun X => (2 * (d : ℝ) * (d : ℝ))⁻¹ ^ 2 *
          ∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
            ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
              X i₁ k₁ * X i₂ k₁ * X j₁ k₂ * X j₂ k₂ := by
      funext X
      rw [quad_gram_uniform_eq hd X, mul_pow,
        sq (∑ k : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d, X i₁ k * X i₂ k), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
    have hq2_int : Integrable (fun X : Samples d => (quadratic (gram X) (uniform d)) ^ 2)
        (sampleLaw d) := by
      rw [hq2_fun]
      exact (integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun k₂ _ =>
        integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
        integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂).const_mul _
    have hE1 : ∫ X : Samples d, quadratic (gram X) (uniform d) ∂sampleLaw d = 1 := by
      simp_rw [quad_gram_uniform_eq hd]
      rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
        integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_sample_entry2 i₁ i₂ k k)]
      have hterm : ∀ k : Fin d, ∫ X : Samples d,
          ∑ i₁ : Rows d, ∑ i₂ : Rows d, X i₁ k * X i₂ k ∂sampleLaw d = 2 * (d : ℝ) := by
        intro k
        rw [integral_finsetSum _ (fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_sample_entry2 i₁ i₂ k k)]
        have hi : ∀ i₁ : Rows d, ∫ X : Samples d, ∑ i₂ : Rows d, X i₁ k * X i₂ k ∂sampleLaw d =
            1 := by
          intro i₁
          rw [integral_finsetSum _ (fun i₂ _ => integrable_sample_entry2 i₁ i₂ k k)]
          have hj : ∀ i₂ : Rows d, ∫ X : Samples d, X i₁ k * X i₂ k ∂sampleLaw d =
              if i₁ = i₂ then 1 else 0 := fun i₂ => by
            simpa [Prod.ext_iff] using sample_integral_entry2 (i₁, k) (i₂, k)
          simp_rw [hj]
          simp
        simp_rw [hi]
        simp [Fintype.card_fin]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hE2 : ∫ X : Samples d, (quadratic (gram X) (uniform d)) ^ 2 ∂sampleLaw d =
        1 + 2 / (d : ℝ) := by
      rw [hq2_fun, integral_const_mul]
      have hsum_int : ∫ X : Samples d,
          (∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
            ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
              X i₁ k₁ * X i₂ k₁ * X j₁ k₂ * X j₂ k₂) ∂sampleLaw d =
          ∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
            ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
              ∫ X : Samples d, X i₁ k₁ * X i₂ k₁ * X j₁ k₂ * X j₂ k₂ ∂sampleLaw d := by
        rw [integral_finsetSum _ (fun k₁ _ => integrable_finsetSum _ fun i₁ _ =>
          integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun k₂ _ =>
          integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [integral_finsetSum _ (fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [integral_finsetSum _ (fun i₂ _ => integrable_finsetSum _ fun k₂ _ =>
          integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [integral_finsetSum _ (fun k₂ _ => integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [integral_finsetSum _ (fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        exact integral_finsetSum _ (fun j₂ _ =>
          integrable_sample_entry4 i₁ i₂ j₁ j₂ k₁ k₁ k₂ k₂)
      rw [hsum_int]
      have hterm : ∀ k₁ k₂ : Fin d, ∀ i₁ i₂ j₁ j₂ : Rows d,
          ∫ X : Samples d, X i₁ k₁ * X i₂ k₁ * X j₁ k₂ * X j₂ k₂ ∂sampleLaw d =
            (if i₁ = i₂ ∧ j₁ = j₂ then (1 : ℝ) else 0) +
            (if k₁ = k₂ then
              (if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
              (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0)
            else 0) := by
        intro k₁ k₂ i₁ i₂ j₁ j₂
        rw [sample_integral_entry4 (i₁, k₁) (i₂, k₁) (j₁, k₂) (j₂, k₂)]
        by_cases hk : k₁ = k₂
        · subst hk
          by_cases h12 : i₁ = i₂
          · subst h12
            by_cases h34 : j₁ = j₂
            · subst h34
              by_cases h13 : i₁ = j₁
              · subst h13; simp; norm_num
              · simp [Prod.ext_iff, h13]
            · by_cases h13 : i₁ = j₁
              · subst h13; simp [Prod.ext_iff, h34]
              · by_cases h14 : i₁ = j₂
                · subst h14; simp [Prod.ext_iff, h34, Ne.symm h34]
                · simp [Prod.ext_iff, h34, h13, h14]
          · by_cases h34 : j₁ = j₂
            · subst h34
              by_cases h13 : i₁ = j₁
              · subst h13; simp [Prod.ext_iff, h12, Ne.symm h12]
              · by_cases h23 : i₂ = j₁
                · subst h23; simp [Prod.ext_iff, h12]
                · simp [Prod.ext_iff, h12, h13, h23]
            · by_cases h13 : i₁ = j₁
              · subst h13
                by_cases h24 : i₂ = j₂
                · subst h24; simp [Prod.ext_iff, h12]
                · by_cases h14 : i₁ = j₂
                  · exfalso; exact h34 h14
                  · simp [Prod.ext_iff, h12, h34, h24]
              · by_cases h14 : i₁ = j₂
                · subst h14
                  by_cases h23 : i₂ = j₁
                  · subst h23; simp [Prod.ext_iff, h12]
                  · simp [Prod.ext_iff, h12, h34, h23]
                · simp [Prod.ext_iff, h12, h34, h13, h14]
        · by_cases h12 : i₁ = i₂ <;> by_cases h34 : j₁ = j₂ <;>
            simp [Prod.ext_iff, h12, h34, hk]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hpartA : (∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
          ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
            (if i₁ = i₂ ∧ j₁ = j₂ then (1 : ℝ) else 0)) = 4 * (d : ℝ) ^ 4 := by
        have hjj : ∀ i₁ i₂ : Rows d, (∑ j₁ : Rows d, ∑ j₂ : Rows d,
            (if i₁ = i₂ ∧ j₁ = j₂ then (1 : ℝ) else 0)) =
            if i₁ = i₂ then 2 * (d : ℝ) else 0 := by
          intro i₁ i₂
          by_cases h : i₁ = i₂
          · subst h; simp [Fintype.card_fin]
          · simp [h]
        simp_rw [hjj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hii : (∑ i₁ : Rows d, ∑ i₂ : Rows d, if i₁ = i₂ then 2 * (d : ℝ) else 0) =
            4 * (d : ℝ) ^ 2 := by
          simp [Fintype.card_fin]; ring
        simp_rw [← Finset.mul_sum, hii]
        ring
      have hpartB : (∑ k₁ : Fin d, ∑ i₁ : Rows d, ∑ i₂ : Rows d,
          ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
            (if k₁ = k₂ then
              (if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
              (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0)
            else 0)) = 8 * (d : ℝ) ^ 3 := by
        have hinner : (∑ i₁ : Rows d, ∑ i₂ : Rows d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
            ((if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
              (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0))) = 8 * (d : ℝ) ^ 2 := by
          have hadd : ∀ i₁ i₂ : Rows d, (∑ j₁ : Rows d, ∑ j₂ : Rows d,
              ((if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
                (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0))) = 2 := by
            intro i₁ i₂
            have h1 : ∀ j₁ : Rows d, (∑ j₂ : Rows d,
                ((if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
                  (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0))) =
                (if i₁ = j₁ then 1 else 0) + (if i₂ = j₁ then 1 else 0) := by
              intro j₁
              rw [Finset.sum_add_distrib]
              congr 1
              · by_cases h : i₁ = j₁ <;> simp [h]
              · by_cases h : i₂ = j₁ <;> simp [h]
            simp_rw [h1, Finset.sum_add_distrib]
            simp
            norm_num
          simp_rw [hadd]
          simp [Fintype.card_fin]; ring
        have hstep : ∀ k₁ : Fin d, (∑ i₁ : Rows d, ∑ i₂ : Rows d,
            ∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
              (if k₁ = k₂ then
                (if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
                (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0)
              else 0)) = 8 * (d : ℝ) ^ 2 := by
          intro k₁
          have h1 : ∀ i₁ i₂ : Rows d, (∑ k₂ : Fin d, ∑ j₁ : Rows d, ∑ j₂ : Rows d,
              if k₁ = k₂ then
                (if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
                (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0)
              else 0) =
              ∑ j₁ : Rows d, ∑ j₂ : Rows d,
                ((if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℝ) else 0) +
                  (if i₁ = j₂ ∧ i₂ = j₁ then (1 : ℝ) else 0)) := by
            intro i₁ i₂
            rw [Finset.sum_eq_single k₁]
            · simp
            · intro k₂ _ hk₂; simp [Ne.symm hk₂]
            · simp
          simp_rw [h1]
          exact hinner
        simp_rw [hstep]
        simp [Fintype.card_fin]; ring
      rw [hpartA, hpartB]
      field_simp
      ring
    have hfun : (fun X : Samples d => (quadratic (gram X) (uniform d) - 1) ^ 2) =
        fun X => (quadratic (gram X) (uniform d)) ^ 2 -
          2 * quadratic (gram X) (uniform d) + 1 := by funext X; ring
    rw [hfun, integral_add, integral_sub, integral_const_mul, hE2, hE1]
    · simp; linarith
    · exact hq2_int
    · exact hq1_int.const_mul 2
    · exact hq2_int.sub (hq1_int.const_mul 2)
    · exact integrable_const 1
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma part3 : ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (first d)) 1 := by
  intro ε hε
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hle : ∀ᶠ d in atTop,
      ((sampleLaw d) {X | ε < |quadratic (entrywiseSquare X) (first d) - 1|}).toReal ≤
        ((sampleLaw d) {X | δ < |quadratic (gram X) (first d) - 1|}).toReal := by
    refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    let z : Rows d := ⟨0, by omega⟩
    have hsub : {X | ε < |quadratic (entrywiseSquare X) (first d) - 1|} ⊆
        {X | δ < |quadratic (gram X) (first d) - 1|} := by
      intro X hX
      have hq1 : quadratic (gram X) (first d) = gram X z z := by
        simp only [quadratic, first]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [z]
          · intro j _ hj; simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]
        · simp
      have hq3 : quadratic (entrywiseSquare X) (first d) = (gram X z z) ^ 2 := by
        simp only [quadratic, entrywiseSquare, first]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [z]
          · intro j _ hj; simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]
        · simp
      rw [Set.mem_ofPred_eq, hq1]
      rw [Set.mem_ofPred_eq, hq3] at hX
      by_contra hnot
      push Not at hnot
      have h1 : |gram X z z - 1| ≤ ε / 3 := hnot.trans (min_le_left _ _)
      have h2 : |gram X z z - 1| ≤ 1 := hnot.trans (min_le_right _ _)
      have hadd : |gram X z z + 1| ≤ 3 := by
        have := abs_add_le (gram X z z - 1) 2
        have h3 : gram X z z + 1 = (gram X z z - 1) + 2 := by ring
        rw [h3]
        linarith [show |(2 : ℝ)| = 2 by norm_num]
      have hprod : |(gram X z z) ^ 2 - 1| ≤ ε := by
        have h4 : (gram X z z) ^ 2 - 1 = (gram X z z - 1) * (gram X z z + 1) := by ring
        rw [h4, abs_mul]
        nlinarith [abs_nonneg (gram X z z - 1), abs_nonneg (gram X z z + 1)]
      linarith
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (part1 δ hδ)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hle

noncomputable def offDiag (d : ℕ) : Finset (Rows d × Rows d) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

noncomputable def diagPart (d : ℕ) (X : Samples d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, (gram X i i) ^ 2

noncomputable def offDiagPart (d : ℕ) (X : Samples d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ p ∈ offDiag d, (gram X p.1 p.2) ^ 2

lemma quad_entrywise_uniform_split {d : ℕ} (hd : 0 < d) (X : Samples d) :
    quadratic (entrywiseSquare X) (uniform d) = diagPart d X + offDiagPart d X := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hprod : (Real.sqrt (2 * (d : ℝ)))⁻¹ * (Real.sqrt (2 * (d : ℝ)))⁻¹ =
      (2 * (d : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
  have hq : quadratic (entrywiseSquare X) (uniform d) =
      (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ∑ j : Rows d, (gram X i j) ^ 2 := by
    simp only [quadratic, entrywiseSquare, uniform]
    calc ∑ i : Rows d, ∑ j : Rows d,
          (Real.sqrt (2 * (d : ℝ)))⁻¹ * (gram X i j) ^ 2 * (Real.sqrt (2 * (d : ℝ)))⁻¹
        = ∑ i : Rows d, ∑ j : Rows d, (2 * (d : ℝ))⁻¹ * (gram X i j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          calc (Real.sqrt (2 * (d : ℝ)))⁻¹ * (gram X i j) ^ 2 * (Real.sqrt (2 * (d : ℝ)))⁻¹
              = ((Real.sqrt (2 * (d : ℝ)))⁻¹ * (Real.sqrt (2 * (d : ℝ)))⁻¹) *
                  (gram X i j) ^ 2 := by ring
            _ = (2 * (d : ℝ))⁻¹ * (gram X i j) ^ 2 := by rw [hprod]
      _ = (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ∑ j : Rows d, (gram X i j) ^ 2 := by
          simp_rw [← Finset.mul_sum]
  rw [hq, diagPart, offDiagPart, ← mul_add]
  congr 1
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Rows d × Rows d => p.1 = p.2)]
  congr 1
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp

lemma abs_sq_sub_one_le (u : ℝ) {r : ℝ} (hr : 0 < r) :
    |u ^ 2 - 1| ≤ (1 + r) * (u - 1) ^ 2 + r⁻¹ := by
  have h1 : |u ^ 2 - 1| ≤ (u - 1) ^ 2 + 2 * |u - 1| := by
    have heq : u ^ 2 - 1 = (u - 1) ^ 2 + 2 * (u - 1) := by ring
    rw [heq]
    calc |(u - 1) ^ 2 + 2 * (u - 1)|
        ≤ |(u - 1) ^ 2| + |2 * (u - 1)| := abs_add_le _ _
      _ = (u - 1) ^ 2 + 2 * |u - 1| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos two_pos]
  have h2 : 2 * |u - 1| ≤ r * (u - 1) ^ 2 + r⁻¹ := by
    have hsq : 0 ≤ (r * |u - 1| - 1) ^ 2 := sq_nonneg _
    have hmul : r * (2 * |u - 1|) ≤ r * (r * (u - 1) ^ 2 + r⁻¹) := by
      calc r * (2 * |u - 1|) = 2 * r * |u - 1| := by ring
        _ ≤ r ^ 2 * |u - 1| ^ 2 + 1 := by nlinarith
        _ = r * (r * (u - 1) ^ 2 + r⁻¹) := by
            rw [sq_abs, mul_add, mul_inv_cancel₀ hr.ne']
            ring
    exact le_of_mul_le_mul_left hmul hr
  linarith

lemma part4_diag : ConvergesInProbability diagPart 1 := by
  let B : ℕ → ℝ := fun d => (1 + Real.sqrt d) * (2 / (d : ℝ)) + (Real.sqrt d)⁻¹
  have hB : Tendsto B atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have h1 : Tendsto (fun d : ℕ => 2 / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun d : ℕ => 2 * (Real.sqrt (d : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_sqrt
    have hev : B =ᶠ[atTop] fun d : ℕ => 2 / (d : ℝ) + 2 * (Real.sqrt (d : ℝ))⁻¹ +
        (Real.sqrt (d : ℝ))⁻¹ := by
      refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      have hsr_ne : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
      dsimp only [B]
      field_simp [hd_pos.ne', hsr_ne]
      linear_combination 2 * hsq
    refine Tendsto.congr' hev.symm ?_
    simpa using (h1.add h2).add hinv_sqrt
  refine tendsto_prob_of_L1 (B := B) ?_ ?_ hB
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have h1 : Integrable (fun X : Samples d => diagPart d X - 1) (sampleLaw d) :=
      ((integrable_finsetSum _ fun i _ => integrable_gram_sq i i).const_mul _).sub
        (integrable_const 1)
    exact h1.abs
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hpt : ∀ X : Samples d, |diagPart d X - 1| ≤
        (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 +
          (Real.sqrt d)⁻¹) := by
      intro X
      have heq : diagPart d X - 1 = (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ((gram X i i) ^ 2 - 1) := by
        simp only [diagPart, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        field_simp [hd_pos.ne']
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * d))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ i : Rows d, ((gram X i i) ^ 2 - 1)|
          ≤ ∑ i : Rows d, |(gram X i i) ^ 2 - 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Rows d, ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 + (Real.sqrt d)⁻¹) :=
            Finset.sum_le_sum fun i _ => abs_sq_sub_one_le (gram X i i) hsr_pos
    have hintL : Integrable (fun X : Samples d => |diagPart d X - 1|) (sampleLaw d) :=
      (((integrable_finsetSum _ fun i _ => integrable_gram_sq i i).const_mul _).sub
        (integrable_const 1)).abs
    have hintR : Integrable (fun X : Samples d =>
        (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 +
          (Real.sqrt d)⁻¹)) (sampleLaw d) := by
      refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
      exact ((diag_gram_L2 hd i).1.const_mul _).add (integrable_const _)
    have hsum_int : ∫ X : Samples d, ∑ i : Rows d,
        ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 + (Real.sqrt d)⁻¹) ∂sampleLaw d =
        ∑ i : Rows d, ∫ X : Samples d,
          ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 + (Real.sqrt d)⁻¹) ∂sampleLaw d :=
      integral_finsetSum _ fun i _ => ((diag_gram_L2 hd i).1.const_mul _).add (integrable_const _)
    calc ∫ X : Samples d, |diagPart d X - 1| ∂sampleLaw d
        ≤ ∫ X : Samples d, (2 * (d : ℝ))⁻¹ * ∑ i : Rows d,
            ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 + (Real.sqrt d)⁻¹) ∂sampleLaw d :=
          integral_mono hintL hintR hpt
      _ = B d := by
          rw [integral_const_mul, hsum_int]
          have hi : ∀ i : Rows d, ∫ X : Samples d,
              ((1 + Real.sqrt d) * (gram X i i - 1) ^ 2 + (Real.sqrt d)⁻¹) ∂sampleLaw d =
              B d := by
            intro i
            rw [integral_add ((diag_gram_L2 hd i).1.const_mul _) (integrable_const _),
              integral_const_mul, (diag_gram_L2 hd i).2]
            simp [B]
          simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp [hd_pos.ne']

lemma offdiag_gram_sq_integral {d : ℕ} (hd : 0 < d) {i j : Rows d} (hij : i ≠ j) :
    ∫ X : Samples d, (gram X i j) ^ 2 ∂sampleLaw d = (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfun : (fun X : Samples d => (gram X i j) ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        (X i k₁ * X i k₂) * (X j k₁ * X j k₂) := by
    funext X
    rw [gram_apply, mul_pow, sq (∑ k : Fin d, X i k * X j k), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  have hsum_int : ∫ X : Samples d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d =
      ∑ k₁ : Fin d, ∫ X : Samples d,
        ∑ k₂ : Fin d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d :=
    integral_finsetSum _ fun k₁ _ =>
      integrable_finsetSum _ fun k₂ _ => by
        simpa [mul_assoc] using integrable_sample_entry4 i i j j k₁ k₂ k₁ k₂
  rw [hfun, integral_const_mul, hsum_int]
  have hsum : (∑ k₁ : Fin d, ∫ X : Samples d,
      ∑ k₂ : Fin d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d) = (d : ℝ) := by
    have hinner : ∀ k₁ : Fin d, ∫ X : Samples d,
        ∑ k₂ : Fin d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d = 1 := by
      intro k₁
      have h1 : ∫ X : Samples d, ∑ k₂ : Fin d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d =
          ∑ k₂ : Fin d, ∫ X : Samples d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d :=
        integral_finsetSum _ fun k₂ _ => by
          simpa [mul_assoc] using integrable_sample_entry4 i i j j k₁ k₂ k₁ k₂
      rw [h1]
      have hterm : ∀ k₂ : Fin d,
          ∫ X : Samples d, (X i k₁ * X i k₂) * (X j k₁ * X j k₂) ∂sampleLaw d =
            if k₁ = k₂ then 1 else 0 := by
        intro k₂
        rw [sample_integral_row2 hij (fun x => x k₁ * x k₂) (fun x => x k₁ * x k₂),
          row_integral_entry2 k₁ k₂]
        split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp
  rw [hsum]
  field_simp

lemma offdiag_gram_sq_mul_disjoint {d : ℕ} (hd : 0 < d)
    {i j i' j' : Rows d} (hij : i ≠ j) (hi'j' : i' ≠ j')
    (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j') :
    ∫ X : Samples d, (gram X i j) ^ 2 * (gram X i' j') ^ 2 ∂sampleLaw d = (d : ℝ)⁻¹ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfun : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i' j') ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 4 * ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂) * (X j k₁ * X j k₂) * (X i' l₁ * X i' l₂) * (X j' l₁ * X j' l₂) := by
    funext X
    simp only [gram_apply, mul_pow]
    have hmul : (d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j k) ^ 2 *
        ((d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i' k * X j' k) ^ 2) =
        (d : ℝ)⁻¹ ^ 4 * ((∑ k : Fin d, X i k * X j k) ^ 2 *
          (∑ l : Fin d, X i' l * X j' l) ^ 2) := by ring
    rw [hmul, sum_sq_mul_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  rw [hfun, integral_const_mul]
  have hsum_int : ∫ X : Samples d,
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂) * (X j k₁ * X j k₂) * (X i' l₁ * X i' l₂) * (X j' l₁ * X j' l₂))
        ∂sampleLaw d =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        ∫ X : Samples d,
          (X i k₁ * X i k₂) * (X j k₁ * X j k₂) * (X i' l₁ * X i' l₂) * (X j' l₁ * X j' l₂)
          ∂sampleLaw d := by
    rw [integral_finsetSum _ (fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
      integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      integrable_sample_entry8 i i j j i' i' j' j' k₁ k₂ k₁ k₂ l₁ l₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum _ (fun k₂ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun l₂ _ =>
      integrable_sample_entry8 i i j j i' i' j' j' k₁ k₂ k₁ k₂ l₁ l₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum _ (fun l₁ _ => integrable_finsetSum _ fun l₂ _ =>
      integrable_sample_entry8 i i j j i' i' j' j' k₁ k₂ k₁ k₂ l₁ l₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    exact integral_finsetSum _ (fun l₂ _ =>
      integrable_sample_entry8 i i j j i' i' j' j' k₁ k₂ k₁ k₂ l₁ l₂ l₁ l₂)
  rw [hsum_int]
  have hterm : ∀ k₁ k₂ l₁ l₂ : Fin d,
      ∫ X : Samples d,
        (X i k₁ * X i k₂) * (X j k₁ * X j k₂) * (X i' l₁ * X i' l₂) * (X j' l₁ * X j' l₂)
        ∂sampleLaw d =
      (if k₁ = k₂ then (1 : ℝ) else 0) * (if l₁ = l₂ then (1 : ℝ) else 0) := by
    intro k₁ k₂ l₁ l₂
    rw [sample_integral_row4 hij h1 h2 h3 h4 hi'j'
      (fun x => x k₁ * x k₂) (fun x => x k₁ * x k₂)
      (fun x => x l₁ * x l₂) (fun x => x l₁ * x l₂)]
    rw [row_integral_entry2 k₁ k₂, row_integral_entry2 l₁ l₂]
    split_ifs <;> norm_num
  simp_rw [hterm]
  have hsum : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
      (if k₁ = k₂ then (1 : ℝ) else 0) * (if l₁ = l₂ then (1 : ℝ) else 0)) = (d : ℝ) ^ 2 := by
    simp [Fintype.card_fin]; ring
  rw [hsum]
  field_simp

lemma offdiag_gram_sq_mul_one {d : ℕ} (hd : 0 < d)
    {i j j' : Rows d} (hij : i ≠ j) (hij' : i ≠ j') (hjj' : j ≠ j') :
    ∫ X : Samples d, (gram X i j) ^ 2 * (gram X i j') ^ 2 ∂sampleLaw d =
      (d : ℝ)⁻¹ ^ 2 + 2 * (d : ℝ)⁻¹ ^ 3 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfun : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i j') ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 4 * ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂) * (X j' l₁ * X j' l₂) := by
    funext X
    simp only [gram_apply, mul_pow]
    have hmul : (d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j k) ^ 2 *
        ((d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j' k) ^ 2) =
        (d : ℝ)⁻¹ ^ 4 * ((∑ k : Fin d, X i k * X j k) ^ 2 *
          (∑ l : Fin d, X i l * X j' l) ^ 2) := by ring
    rw [hmul, sum_sq_mul_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  rw [hfun, integral_const_mul]
  have hsum_int : ∫ X : Samples d,
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂) * (X j' l₁ * X j' l₂))
        ∂sampleLaw d =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        ∫ X : Samples d,
          (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂) * (X j' l₁ * X j' l₂)
          ∂sampleLaw d := by
    have hint8 : ∀ k₁ k₂ l₁ l₂ : Fin d, Integrable (fun X : Samples d =>
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂) * (X j' l₁ * X j' l₂))
        (sampleLaw d) := fun k₁ k₂ l₁ l₂ => by
      simpa [mul_assoc] using integrable_sample_entry8 i i i i j j j' j' k₁ k₂ l₁ l₂ k₁ k₂ l₁ l₂
    rw [integral_finsetSum _ (fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
      integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum _ (fun k₂ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum _ (fun l₁ _ => integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    exact integral_finsetSum _ (fun l₂ _ => hint8 k₁ k₂ l₁ l₂)
  rw [hsum_int]
  have hterm : ∀ k₁ k₂ l₁ l₂ : Fin d,
      ∫ X : Samples d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂) * (X j' l₁ * X j' l₂)
        ∂sampleLaw d =
      if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) + if k₁ = l₁ then 2 else 0 else 0 := by
    intro k₁ k₂ l₁ l₂
    rw [sample_integral_row3 hij hij' hjj'
      (fun x => x k₁ * x k₂ * x l₁ * x l₂) (fun x => x k₁ * x k₂) (fun x => x l₁ * x l₂),
      row_integral_entry2 k₁ k₂, row_integral_entry2 l₁ l₂, row_integral_entry4 k₁ k₂ l₁ l₂]
    by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂
    · subst hk; subst hl
      by_cases hkl : k₁ = l₁
      · subst hkl; simp; norm_num
      · simp [hkl]
    · simp [hk, hl]
    · simp [hk, hl]
    · simp [hk, hl]
  simp_rw [hterm]
  have hsum : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
      if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) + if k₁ = l₁ then 2 else 0 else 0) =
      (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
    have h1 : ∀ k₁ l₁ : Fin d, (∑ k₂ : Fin d, ∑ l₂ : Fin d,
        if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) + if k₁ = l₁ then 2 else 0 else 0) =
        (1 : ℝ) + if k₁ = l₁ then 2 else 0 := by
      intro k₁ l₁
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single l₁]
        · simp
        · intro l₂ _ hl₂; simp [Ne.symm hl₂]
        · simp
      · intro k₂ _ hk₂
        refine Finset.sum_eq_zero fun l₂ _ => ?_
        simp [Ne.symm hk₂]
      · simp
    have hswap : ∀ k₁ : Fin d, (∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) + if k₁ = l₁ then 2 else 0 else 0) =
        ∑ l₁ : Fin d, ∑ k₂ : Fin d, ∑ l₂ : Fin d,
          if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) + if k₁ = l₁ then 2 else 0 else 0 :=
      fun k₁ => Finset.sum_comm
    simp_rw [hswap, h1, Finset.sum_add_distrib]
    simp [Fintype.card_fin]; ring
  rw [hsum]
  field_simp

lemma offdiag_gram_sq_mul_same {d : ℕ} (hd : 0 < d) {i j : Rows d} (hij : i ≠ j) :
    ∫ X : Samples d, (gram X i j) ^ 2 * (gram X i j) ^ 2 ∂sampleLaw d ≤
      3 * (d : ℝ)⁻¹ ^ 2 + 8 * (d : ℝ)⁻¹ ^ 3 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfun : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i j) ^ 2) =
      fun X => (d : ℝ)⁻¹ ^ 4 * ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂) := by
    funext X
    simp only [gram_apply, mul_pow]
    have hmul : (d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j k) ^ 2 *
        ((d : ℝ)⁻¹ ^ 2 * (∑ k : Fin d, X i k * X j k) ^ 2) =
        (d : ℝ)⁻¹ ^ 4 * ((∑ k : Fin d, X i k * X j k) ^ 2 *
          (∑ l : Fin d, X i l * X j l) ^ 2) := by ring
    rw [hmul, sum_sq_mul_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  rw [hfun, integral_const_mul]
  have hsum_int : ∫ X : Samples d,
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂))
        ∂sampleLaw d =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        ∫ X : Samples d,
          (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂)
          ∂sampleLaw d := by
    have hint8 : ∀ k₁ k₂ l₁ l₂ : Fin d, Integrable (fun X : Samples d =>
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂))
        (sampleLaw d) := fun k₁ k₂ l₁ l₂ => by
      simpa [mul_assoc] using integrable_sample_entry8 i i i i j j j j k₁ k₂ l₁ l₂ k₁ k₂ l₁ l₂
    rw [integral_finsetSum _ (fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
      integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum _ (fun k₂ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum _ (fun l₁ _ => integrable_finsetSum _ fun l₂ _ => hint8 k₁ k₂ l₁ l₂)]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    exact integral_finsetSum _ (fun l₂ _ => hint8 k₁ k₂ l₁ l₂)
  rw [hsum_int]
  have hterm : ∀ k₁ k₂ l₁ l₂ : Fin d,
      ∫ X : Samples d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂)
        ∂sampleLaw d ≤
      (if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0) +
      (if k₁ = l₁ ∧ k₂ = l₂ then (1 : ℝ) else 0) +
      (if k₁ = l₂ ∧ k₂ = l₁ then (1 : ℝ) else 0) +
      (if k₁ = k₂ ∧ k₁ = l₁ ∧ k₁ = l₂ then (8 : ℝ) else 0) := by
    intro k₁ k₂ l₁ l₂
    rw [sample_integral_row2 hij
      (fun x => x k₁ * x k₂ * x l₁ * x l₂) (fun x => x k₁ * x k₂ * x l₁ * x l₂),
      row_integral_entry4 k₁ k₂ l₁ l₂]
    by_cases hA : k₁ = k₂ ∧ k₁ = l₁ ∧ k₁ = l₂
    · rcases hA with ⟨rfl, rfl, rfl⟩; simp; norm_num
    · rw [if_neg hA]
      by_cases hB : (k₁ = k₂ ∧ l₁ = l₂ ∧ k₁ ≠ l₁) ∨ (k₁ = l₁ ∧ k₂ = l₂ ∧ k₁ ≠ k₂) ∨
          (k₁ = l₂ ∧ k₂ = l₁ ∧ k₁ ≠ k₂)
      · rw [if_pos hB]
        rcases hB with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
          simp [h, Ne.symm h]
      · rw [if_neg hB]
        have hnn : (0 : ℝ) ≤
            (if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0) +
            (if k₁ = l₁ ∧ k₂ = l₂ then (1 : ℝ) else 0) +
            (if k₁ = l₂ ∧ k₂ = l₁ then (1 : ℝ) else 0) +
            (if k₁ = k₂ ∧ k₁ = l₁ ∧ k₁ = l₂ then (8 : ℝ) else 0) := by
          positivity
        simpa using hnn
  have hsum_le : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
      ∫ X : Samples d,
        (X i k₁ * X i k₂ * X i l₁ * X i l₂) * (X j k₁ * X j k₂ * X j l₁ * X j l₂)
        ∂sampleLaw d) ≤ 3 * (d : ℝ) ^ 2 + 8 * (d : ℝ) := by
    refine (Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
      Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun l₂ _ => hterm k₁ k₂ l₁ l₂).trans ?_
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
      have ha : ∀ k₁ l₁ : Fin d, (∑ k₂ : Fin d, ∑ l₂ : Fin d,
          if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0) = 1 := by
        intro k₁ l₁
        rw [Finset.sum_eq_single k₁]
        · rw [Finset.sum_eq_single l₁]
          · simp
          · intro l₂ _ hl₂; simp [Ne.symm hl₂]
          · simp
        · intro k₂ _ hk₂
          refine Finset.sum_eq_zero fun l₂ _ => ?_
          simp [Ne.symm hk₂]
        · simp
      have hswap : ∀ k₁ : Fin d, (∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
          if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0) =
          ∑ l₁ : Fin d, ∑ k₂ : Fin d, ∑ l₂ : Fin d,
            if k₁ = k₂ ∧ l₁ = l₂ then (1 : ℝ) else 0 := fun k₁ => Finset.sum_comm
      simp_rw [hswap, ha]
      simp [Fintype.card_fin]; ring
    have h2 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        if k₁ = l₁ ∧ k₂ = l₂ then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
      have ha : ∀ k₁ k₂ : Fin d, (∑ l₁ : Fin d, ∑ l₂ : Fin d,
          if k₁ = l₁ ∧ k₂ = l₂ then (1 : ℝ) else 0) = 1 := by
        intro k₁ k₂
        rw [Finset.sum_eq_single k₁]
        · rw [Finset.sum_eq_single k₂]
          · simp
          · intro l₂ _ hl₂; simp [Ne.symm hl₂]
          · simp
        · intro l₁ _ hl₁
          refine Finset.sum_eq_zero fun l₂ _ => ?_
          simp [Ne.symm hl₁]
        · simp
      simp_rw [ha]
      simp [Fintype.card_fin]; ring
    have h3 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        if k₁ = l₂ ∧ k₂ = l₁ then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
      have ha : ∀ k₁ k₂ : Fin d, (∑ l₁ : Fin d, ∑ l₂ : Fin d,
          if k₁ = l₂ ∧ k₂ = l₁ then (1 : ℝ) else 0) = 1 := by
        intro k₁ k₂
        rw [Finset.sum_eq_single k₂]
        · rw [Finset.sum_eq_single k₁]
          · simp
          · intro l₂ _ hl₂; simp [Ne.symm hl₂]
          · simp
        · intro l₁ _ hl₁
          refine Finset.sum_eq_zero fun l₂ _ => ?_
          simp [Ne.symm hl₁]
        · simp
      simp_rw [ha]
      simp [Fintype.card_fin]; ring
    have h4 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
        if k₁ = k₂ ∧ k₁ = l₁ ∧ k₁ = l₂ then (8 : ℝ) else 0) = 8 * (d : ℝ) := by
      have ha : ∀ k₁ : Fin d, (∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
          if k₁ = k₂ ∧ k₁ = l₁ ∧ k₁ = l₂ then (8 : ℝ) else 0) = 8 := by
        intro k₁
        rw [Finset.sum_eq_single k₁]
        · rw [Finset.sum_eq_single k₁]
          · rw [Finset.sum_eq_single k₁]
            · simp
            · intro l₂ _ hl₂; simp [Ne.symm hl₂]
            · simp
          · intro l₁ _ hl₁
            refine Finset.sum_eq_zero fun l₂ _ => ?_
            simp [Ne.symm hl₁]
          · simp
        · intro k₂ _ hk₂
          refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_
          simp [Ne.symm hk₂]
        · simp
      simp_rw [ha]
      simp; ring
    rw [h1, h2, h3, h4]
    linarith
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  have hle : (d : ℝ)⁻¹ ^ 4 * (3 * (d : ℝ) ^ 2 + 8 * (d : ℝ)) =
      3 * (d : ℝ)⁻¹ ^ 2 + 8 * (d : ℝ)⁻¹ ^ 3 := by
    field_simp
  exact hle.le

lemma offdiag_gram_sq_mul_bound {d : ℕ} (hd : 0 < d) {p p' : Rows d × Rows d}
    (hp : p.1 ≠ p.2) (hp' : p'.1 ≠ p'.2) :
    ∫ X : Samples d, (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d -
      (d : ℝ)⁻¹ ^ 2 ≤
      (if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) +
      (if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hinv3_le : (d : ℝ)⁻¹ ^ 3 ≤ (d : ℝ)⁻¹ ^ 2 := by
    have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
    nlinarith [sq_nonneg (d : ℝ)⁻¹]
  have hinv3_nonneg : (0 : ℝ) ≤ (d : ℝ)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hd_pos.le) 3
  rcases p with ⟨i, j⟩
  rcases p' with ⟨i', j'⟩
  dsimp only at hp hp' ⊢
  by_cases h1 : i = i'
  · subst h1
    by_cases h2 : j = j'
    · subst h2
      have hs := offdiag_gram_sq_mul_same hd hp
      have hite1 : ((i, j) = (i, j) ∨ (i, j) = (j, i)) := Or.inl rfl
      have hite2 : (i = i ∨ i = j ∨ j = i ∨ j = j) := Or.inl rfl
      rw [if_pos hite1, if_pos hite2]
      linarith
    · have hs := offdiag_gram_sq_mul_one hd hp hp' h2
      have hite2 : (i = i ∨ i = j ∨ j' = i ∨ j' = j) := Or.inl rfl
      rw [if_pos hite2, hs]
      split_ifs <;> linarith [sq_nonneg (d : ℝ)⁻¹]
  · by_cases h2 : i = j'
    · subst h2
      by_cases h3 : j = i'
      · subst h3
        have hsym : (fun X : Samples d => (gram X i j) ^ 2 * (gram X j i) ^ 2) =
            fun X => (gram X i j) ^ 2 * (gram X i j) ^ 2 := by
          funext X; rw [gram_symm X j i]
        rw [hsym]
        have hs := offdiag_gram_sq_mul_same hd hp
        have hite1 : ((j, i) = (i, j) ∨ (j, i) = (j, i)) := Or.inr rfl
        have hite2 : (j = i ∨ j = j ∨ i = i ∨ i = j) := Or.inr (Or.inl rfl)
        rw [if_pos hite1, if_pos hite2]
        linarith
      · have hsym : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i' i) ^ 2) =
            fun X => (gram X i j) ^ 2 * (gram X i i') ^ 2 := by
          funext X; rw [gram_symm X i' i]
        rw [hsym]
        have hs := offdiag_gram_sq_mul_one hd hp hp'.symm h3
        have hite2 : (i' = i ∨ i' = j ∨ i = i ∨ i = j) := Or.inr (Or.inr (Or.inl rfl))
        rw [if_pos hite2, hs]
        split_ifs <;> linarith [sq_nonneg (d : ℝ)⁻¹]
    · by_cases h3 : j = i'
      · subst h3
        have hsym : (fun X : Samples d => (gram X i j) ^ 2 * (gram X j j') ^ 2) =
            fun X => (gram X j i) ^ 2 * (gram X j j') ^ 2 := by
          funext X; rw [gram_symm X i j]
        rw [hsym]
        have hs := offdiag_gram_sq_mul_one hd hp.symm hp' h2
        have hite2 : (j = i ∨ j = j ∨ j' = i ∨ j' = j) := Or.inr (Or.inl rfl)
        rw [if_pos hite2, hs]
        split_ifs <;> linarith [sq_nonneg (d : ℝ)⁻¹]
      · by_cases h4 : j = j'
        · subst h4
          have hsym : (fun X : Samples d => (gram X i j) ^ 2 * (gram X i' j) ^ 2) =
              fun X => (gram X j i) ^ 2 * (gram X j i') ^ 2 := by
            funext X; rw [gram_symm X i j, gram_symm X i' j]
          rw [hsym]
          have hs := offdiag_gram_sq_mul_one hd hp.symm hp'.symm h1
          have hite2 : (i' = i ∨ i' = j ∨ j = i ∨ j = j) := Or.inr (Or.inr (Or.inr rfl))
          rw [if_pos hite2, hs]
          split_ifs <;> linarith [sq_nonneg (d : ℝ)⁻¹]
        · rw [offdiag_gram_sq_mul_disjoint hd hp hp' h1 h2 h3 h4]
          simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

lemma part4_offdiag : ConvergesInProbability offDiagPart 2 := by
  refine tendsto_prob_of_L2 (B := fun d => 37 / (d : ℝ) ^ 2) ?_ ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have ho1 : Integrable (offDiagPart d) (sampleLaw d) :=
      (integrable_finsetSum _ fun p _ => integrable_gram_sq p.1 p.2).const_mul _
    have ho2 : Integrable (fun X : Samples d => (offDiagPart d X) ^ 2) (sampleLaw d) := by
      have hsq : (fun X : Samples d => (offDiagPart d X) ^ 2) =
          fun X => (2 * (d : ℝ))⁻¹ ^ 2 * ∑ p ∈ offDiag d, ∑ p' ∈ offDiag d,
            (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 := by
        funext X
        simp only [offDiagPart, mul_pow, sq (∑ p ∈ offDiag d, (gram X p.1 p.2) ^ 2),
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      rw [hsq]
      exact (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ =>
        integrable_gram_sq_mul p.1 p.2 p'.1 p'.2).const_mul _
    have hfun : (fun X : Samples d => (offDiagPart d X - 2) ^ 2) =
        fun X => (offDiagPart d X) ^ 2 - 4 * offDiagPart d X + 4 := by funext X; ring
    rw [hfun]
    exact (ho2.sub (ho1.const_mul 4)).add (integrable_const 4)
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_off : ((offDiag d).card : ℝ) = 2 * (d : ℝ) * (2 * (d : ℝ) - 1) := by
      have hsub : offDiag d = (Finset.univ : Finset (Rows d)).offDiag := by
        ext p; simp [offDiag, Finset.mem_offDiag]
      rw [hsub, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have h2d : 2 * d ≤ (2 * d) * (2 * d) := Nat.le_mul_self _
      rw [Nat.cast_sub h2d]
      push_cast
      ring
    have ho1_int : Integrable (offDiagPart d) (sampleLaw d) :=
      (integrable_finsetSum _ fun p _ => integrable_gram_sq p.1 p.2).const_mul _
    have hsq_fun : (fun X : Samples d => (offDiagPart d X) ^ 2) =
        fun X => (2 * (d : ℝ))⁻¹ ^ 2 * ∑ p ∈ offDiag d, ∑ p' ∈ offDiag d,
          (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 := by
      funext X
      simp only [offDiagPart, mul_pow, sq (∑ p ∈ offDiag d, (gram X p.1 p.2) ^ 2),
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    have ho2_int : Integrable (fun X : Samples d => (offDiagPart d X) ^ 2) (sampleLaw d) := by
      rw [hsq_fun]
      exact (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ =>
        integrable_gram_sq_mul p.1 p.2 p'.1 p'.2).const_mul _
    have hE1 : ∫ X : Samples d, offDiagPart d X ∂sampleLaw d = 2 - (d : ℝ)⁻¹ := by
      simp only [offDiagPart]
      rw [integral_const_mul, integral_finsetSum _ (fun p _ => integrable_gram_sq p.1 p.2)]
      have hterm : ∀ p ∈ offDiag d, ∫ X : Samples d, (gram X p.1 p.2) ^ 2 ∂sampleLaw d =
          (d : ℝ)⁻¹ := fun p hp =>
        offdiag_gram_sq_integral hd (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_off]
      field_simp
    have hrow_bd : ∀ p ∈ offDiag d,
        ∑ p' ∈ offDiag d, (∫ X : Samples d,
          (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d - (d : ℝ)⁻¹ ^ 2) ≤
        36 * (d : ℝ)⁻¹ ^ 2 := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hle1 : ∑ p' ∈ offDiag d, (∫ X : Samples d,
          (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d - (d : ℝ)⁻¹ ^ 2) ≤
          ∑ p' ∈ offDiag d,
            ((if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) +
            (if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3
              else 0)) :=
        Finset.sum_le_sum fun p' hp' =>
          offdiag_gram_sq_mul_bound hd hp_ne (Finset.mem_filter.mp hp').2
      have hle2 : ∑ p' ∈ offDiag d,
            ((if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) +
            (if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3
              else 0)) ≤
          ∑ p' : Rows d × Rows d,
            ((if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) +
            (if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3
              else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      have hA : (∑ p' : Rows d × Rows d,
          if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) ≤
          20 * (d : ℝ)⁻¹ ^ 2 := by
        have hpt : ∀ p' : Rows d × Rows d,
            (if p' = p ∨ p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) ≤
            (if p' = p then 10 * (d : ℝ)⁻¹ ^ 2 else 0) +
            (if p' = (p.2, p.1) then 10 * (d : ℝ)⁻¹ ^ 2 else 0) := by
          intro p'
          split_ifs <;> first | linarith [sq_nonneg (d : ℝ)⁻¹] | (exfalso; tauto)
        refine (Finset.sum_le_sum fun p' _ => hpt p').trans ?_
        rw [Finset.sum_add_distrib]
        simp
        linarith
      have hB : (∑ p' : Rows d × Rows d,
          if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) ≤
          16 * (d : ℝ)⁻¹ ^ 2 := by
        have hinv3 : (0 : ℝ) ≤ 2 * (d : ℝ)⁻¹ ^ 3 := by positivity
        have hpt : ∀ p' : Rows d × Rows d,
            (if p'.1 = p.1 ∨ p'.1 = p.2 ∨ p'.2 = p.1 ∨ p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3
              else 0) ≤
            (if p'.1 = p.1 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) +
            (if p'.1 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) +
            (if p'.2 = p.1 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) +
            (if p'.2 = p.2 then 2 * (d : ℝ)⁻¹ ^ 3 else 0) := by
          intro p'; split_ifs <;> first | linarith | (exfalso; tauto)
        refine (Finset.sum_le_sum fun p' _ => hpt p').trans ?_
        simp_rw [Finset.sum_add_distrib]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hs1 : ∀ r : Rows d, (∑ i' : Rows d, ∑ j' : Rows d,
            if i' = r then 2 * (d : ℝ)⁻¹ ^ 3 else 0) = 4 * (d : ℝ)⁻¹ ^ 2 := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp [Fintype.card_fin]; field_simp; ring
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
          · simp
        have hs2 : ∀ r : Rows d, (∑ i' : Rows d, ∑ j' : Rows d,
            if j' = r then 2 * (d : ℝ)⁻¹ ^ 3 else 0) = 4 * (d : ℝ)⁻¹ ^ 2 := by
          intro r
          have h1 : (∑ j' : Rows d, if j' = r then 2 * (d : ℝ)⁻¹ ^ 3 else 0) =
              2 * (d : ℝ)⁻¹ ^ 3 := by rw [Finset.sum_ite_eq']; simp
          simp_rw [h1]
          simp [Fintype.card_fin]; field_simp; ring
        rw [hs1 p.1, hs1 p.2, hs2 p.1, hs2 p.2]
        ring_nf; exact le_rfl
      refine hle1.trans (hle2.trans ?_)
      rw [Finset.sum_add_distrib]
      linarith
    have hE2 : ∫ X : Samples d, (offDiagPart d X) ^ 2 ∂sampleLaw d -
        (∫ X : Samples d, offDiagPart d X ∂sampleLaw d) ^ 2 ≤ 36 / (d : ℝ) ^ 2 := by
      have hE1_sq : (∫ X : Samples d, offDiagPart d X ∂sampleLaw d) ^ 2 =
          (2 * (d : ℝ))⁻¹ ^ 2 * ∑ p ∈ offDiag d, ∑ p' ∈ offDiag d, (d : ℝ)⁻¹ ^ 2 := by
        rw [hE1]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_off]
        field_simp
      rw [hsq_fun, integral_const_mul, integral_finsetSum _ (fun p _ =>
        integrable_finsetSum _ fun p' _ => integrable_gram_sq_mul p.1 p.2 p'.1 p'.2)]
      have hswap : ∀ p : Rows d × Rows d, ∫ X : Samples d,
          ∑ p' ∈ offDiag d, (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d =
          ∑ p' ∈ offDiag d, ∫ X : Samples d,
            (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d := fun p =>
        integral_finsetSum _ (fun p' _ => integrable_gram_sq_mul p.1 p.2 p'.1 p'.2)
      simp_rw [hswap]
      rw [hE1_sq, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_sub : ∑ p ∈ offDiag d,
          ((∑ p' ∈ offDiag d, ∫ X : Samples d,
            (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d) -
            ∑ p' ∈ offDiag d, (d : ℝ)⁻¹ ^ 2) ≤
          ((offDiag d).card : ℝ) * (36 * (d : ℝ)⁻¹ ^ 2) := by
        calc ∑ p ∈ offDiag d, ((∑ p' ∈ offDiag d, _) - ∑ p' ∈ offDiag d, _)
            = ∑ p ∈ offDiag d, ∑ p' ∈ offDiag d,
                (∫ X : Samples d, (gram X p.1 p.2) ^ 2 * (gram X p'.1 p'.2) ^ 2 ∂sampleLaw d -
                  (d : ℝ)⁻¹ ^ 2) := by
              refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_sub_distrib]
          _ ≤ ∑ p ∈ offDiag d, (36 * (d : ℝ)⁻¹ ^ 2) := Finset.sum_le_sum hrow_bd
          _ = ((offDiag d).card : ℝ) * (36 * (d : ℝ)⁻¹ ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((offDiag d).card : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by
        rw [hcard_off]
        nlinarith
      refine (mul_le_mul_of_nonneg_left hsum_sub (by positivity)).trans ?_
      have h1 : (2 * (d : ℝ))⁻¹ ^ 2 * (((offDiag d).card : ℝ) * (36 * (d : ℝ)⁻¹ ^ 2)) ≤
          (2 * (d : ℝ))⁻¹ ^ 2 * ((2 * (d : ℝ)) ^ 2 * (36 * (d : ℝ)⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity))
          (by positivity)
      refine h1.trans ?_
      have heq36 : (2 * (d : ℝ))⁻¹ ^ 2 * ((2 * (d : ℝ)) ^ 2 * (36 * (d : ℝ)⁻¹ ^ 2)) =
          36 / (d : ℝ) ^ 2 := by
        field_simp
      exact heq36.le
    have hfun : (fun X : Samples d => (offDiagPart d X - 2) ^ 2) =
        fun X => (offDiagPart d X) ^ 2 - 4 * offDiagPart d X + 4 := by funext X; ring
    rw [hfun, integral_add, integral_sub, integral_const_mul]
    · have hid : ∫ X : Samples d, (offDiagPart d X) ^ 2 ∂sampleLaw d -
          4 * ∫ X : Samples d, offDiagPart d X ∂sampleLaw d + ∫ _ : Samples d, (4 : ℝ) ∂sampleLaw d =
          (∫ X : Samples d, (offDiagPart d X) ^ 2 ∂sampleLaw d -
            (∫ X : Samples d, offDiagPart d X ∂sampleLaw d) ^ 2) +
          (∫ X : Samples d, offDiagPart d X ∂sampleLaw d - 2) ^ 2 := by
        simp; ring
      rw [hid]
      rw [hE1] at hE2 ⊢
      have hdiff_sq : ((2 - (d : ℝ)⁻¹) - 2) ^ 2 = 1 / (d : ℝ) ^ 2 := by field_simp; ring
      have hsum37 : 36 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 = 37 / (d : ℝ) ^ 2 := by ring
      rw [hdiff_sq]
      linarith
    · exact ho2_int
    · exact ho1_int.const_mul 4
    · exact ho2_int.sub (ho1_int.const_mul 4)
    · exact integrable_const 4
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

lemma part4 : ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (uniform d)) 3 := by
  have hadd := convergesInProbability_add part4_diag part4_offdiag
  intro ε hε
  have hev : (fun d : ℕ => ((sampleLaw d) {X | ε < |quadratic (entrywiseSquare X) (uniform d) - 3|}).toReal)
      =ᶠ[atTop] fun d : ℕ => ((sampleLaw d) {X | ε < |diagPart d X + offDiagPart d X - (1 + 2)|}).toReal := by
    refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    exact congrArg (fun S : Set (Samples d) => ((sampleLaw d) S).toReal) (Set.ext fun X => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, quad_entrywise_uniform_split hd X]
      norm_num)
  exact (hadd ε hε).congr' hev.symm

lemma sum_sq_first {d : ℕ} (hd : 0 < d) : ∑ i : Rows d, (first d i) ^ 2 = 1 := by
  let z : Rows d := ⟨0, by omega⟩
  rw [Finset.sum_eq_single z]
  · simp [first, z]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [first, hi0]
  · simp

lemma sum_sq_uniform {d : ℕ} (hd : 0 < d) : ∑ i : Rows d, (uniform d i) ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt hd_pos.le]
  push_cast
  field_simp

lemma quadratic_sub_lincomb {d : ℕ} (X : Samples d) (a b : ℝ) (v : Rows d → ℝ)
    (hv : ∑ i : Rows d, (v i) ^ 2 = 1) :
    quadratic (entrywiseSquare X - (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v =
      quadratic (entrywiseSquare X) v - a * quadratic (gram X) v - b := by
  simp only [quadratic, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hsplit : ∑ i : Rows d, ∑ j : Rows d,
      v i * (entrywiseSquare X i j - (a * gram X i j + b * if i = j then 1 else 0)) * v j =
      (∑ i : Rows d, ∑ j : Rows d, v i * entrywiseSquare X i j * v j) -
      a * (∑ i : Rows d, ∑ j : Rows d, v i * gram X i j * v j) -
      b * (∑ i : Rows d, ∑ j : Rows d, v i * (if i = j then 1 else 0) * v j) := by
    have hpt : ∀ i j : Rows d,
        v i * (entrywiseSquare X i j - (a * gram X i j + b * if i = j then 1 else 0)) * v j =
        v i * entrywiseSquare X i j * v j -
        a * (v i * gram X i j * v j) -
        b * (v i * (if i = j then 1 else 0) * v j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hone : ∑ i : Rows d, ∑ j : Rows d, v i * (if i = j then (1 : ℝ) else 0) * v j = 1 := by
    have hinner : ∀ i : Rows d,
        ∑ j : Rows d, v i * (if i = j then (1 : ℝ) else 0) * v j = (v i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    simp_rw [hinner, hv]
  rw [hone, mul_one]

lemma part5 (a b : ℝ) :
    Tendsto (fun d : ℕ => ((sampleLaw d) {X |
      ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
        (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
          (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal)
      atTop (𝓝 1) := by
  let δ : ℝ := 1 / (8 * (|a| + 1))
  have hδ : 0 < δ := by positivity
  have hcases : 1 ≤ |1 - (a + b)| ∨ 1 ≤ |3 - (a + b)| := by
    by_contra hnot
    push Not at hnot
    have h1 := abs_lt.mp hnot.1
    have h2 := abs_lt.mp hnot.2
    linarith
  have hbad : ∀ᶠ d in atTop,
      ((sampleLaw d) {X |
        ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal ≤
        if 1 ≤ |1 - (a + b)| then
          ((sampleLaw d) {X | δ < |quadratic (entrywiseSquare X) (first d) - 1|}).toReal +
          ((sampleLaw d) {X | δ < |quadratic (gram X) (first d) - 1|}).toReal
        else
          ((sampleLaw d) {X | δ < |quadratic (entrywiseSquare X) (uniform d) - 3|}).toReal +
          ((sampleLaw d) {X | δ < |quadratic (gram X) (uniform d) - 1|}).toReal := by
    refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    split_ifs with h1
    · have hsub : {X : Samples d | ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|} ⊆
          {X | δ < |quadratic (entrywiseSquare X) (first d) - 1|} ∪
          {X | δ < |quadratic (gram X) (first d) - 1|} := by
        intro X hX
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        by_contra hok
        push Not at hok
        have hv : ∑ i : Rows d, (first d i) ^ 2 = 1 := sum_sq_first hd
        have hq := quadratic_sub_lincomb X a b (first d) hv
        have herr1 : |quadratic (entrywiseSquare X) (first d) - 1| ≤ 1 / 8 := by
          refine hok.1.trans ?_
          dsimp only [δ]
          have : 1 ≤ |a| + 1 := le_add_of_nonneg_left (abs_nonneg a)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have herr2 : |a * (quadratic (gram X) (first d) - 1)| ≤ 1 / 8 := by
          rw [abs_mul]
          have hle : |a| * |quadratic (gram X) (first d) - 1| ≤ |a| * δ :=
            mul_le_mul_of_nonneg_left hok.2 (abs_nonneg a)
          refine hle.trans ?_
          dsimp only [δ]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [abs_nonneg a]
        have hdecomp : 1 - (a + b) =
            (quadratic (entrywiseSquare X) (first d) - a * quadratic (gram X) (first d) - b) -
            (quadratic (entrywiseSquare X) (first d) - 1) +
            a * (quadratic (gram X) (first d) - 1) := by ring
        have htri : |1 - (a + b)| ≤
            |quadratic (entrywiseSquare X) (first d) - a * quadratic (gram X) (first d) - b| +
            |quadratic (entrywiseSquare X) (first d) - 1| +
            |a * (quadratic (gram X) (first d) - 1)| := by
          rw [hdecomp]
          have h_add1 := abs_add_le
            (quadratic (entrywiseSquare X) (first d) - a * quadratic (gram X) (first d) - b -
              (quadratic (entrywiseSquare X) (first d) - 1))
            (a * (quadratic (gram X) (first d) - 1))
          have h_add2 := abs_add_le
            (quadratic (entrywiseSquare X) (first d) - a * quadratic (gram X) (first d) - b)
            (-(quadratic (entrywiseSquare X) (first d) - 1))
          rw [← sub_eq_add_neg, abs_neg] at h_add2
          linarith
        have hlt : (1 / 2 : ℝ) <
            |quadratic (entrywiseSquare X -
              (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) (first d)| := by
          rw [hq]
          linarith
        exact hX ⟨first d, hv, hlt⟩
      have hmu := (measure_mono hsub).trans (measure_union_le (μ := sampleLaw d) _ _)
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
    · have h3 : 1 ≤ |3 - (a + b)| := hcases.resolve_left h1
      have hsub : {X : Samples d | ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|} ⊆
          {X | δ < |quadratic (entrywiseSquare X) (uniform d) - 3|} ∪
          {X | δ < |quadratic (gram X) (uniform d) - 1|} := by
        intro X hX
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        by_contra hok
        push Not at hok
        have hv : ∑ i : Rows d, (uniform d i) ^ 2 = 1 := sum_sq_uniform hd
        have hq := quadratic_sub_lincomb X a b (uniform d) hv
        have herr1 : |quadratic (entrywiseSquare X) (uniform d) - 3| ≤ 1 / 8 := by
          refine hok.1.trans ?_
          dsimp only [δ]
          have : 1 ≤ |a| + 1 := le_add_of_nonneg_left (abs_nonneg a)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have herr2 : |a * (quadratic (gram X) (uniform d) - 1)| ≤ 1 / 8 := by
          rw [abs_mul]
          have hle : |a| * |quadratic (gram X) (uniform d) - 1| ≤ |a| * δ :=
            mul_le_mul_of_nonneg_left hok.2 (abs_nonneg a)
          refine hle.trans ?_
          dsimp only [δ]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [abs_nonneg a]
        have hdecomp : 3 - (a + b) =
            (quadratic (entrywiseSquare X) (uniform d) - a * quadratic (gram X) (uniform d) - b) -
            (quadratic (entrywiseSquare X) (uniform d) - 3) +
            a * (quadratic (gram X) (uniform d) - 1) := by ring
        have htri : |3 - (a + b)| ≤
            |quadratic (entrywiseSquare X) (uniform d) - a * quadratic (gram X) (uniform d) - b| +
            |quadratic (entrywiseSquare X) (uniform d) - 3| +
            |a * (quadratic (gram X) (uniform d) - 1)| := by
          rw [hdecomp]
          have h_add1 := abs_add_le
            (quadratic (entrywiseSquare X) (uniform d) - a * quadratic (gram X) (uniform d) - b -
              (quadratic (entrywiseSquare X) (uniform d) - 3))
            (a * (quadratic (gram X) (uniform d) - 1))
          have h_add2 := abs_add_le
            (quadratic (entrywiseSquare X) (uniform d) - a * quadratic (gram X) (uniform d) - b)
            (-(quadratic (entrywiseSquare X) (uniform d) - 3))
          rw [← sub_eq_add_neg, abs_neg] at h_add2
          linarith
        have hlt : (1 / 2 : ℝ) <
            |quadratic (entrywiseSquare X -
              (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) (uniform d)| := by
          rw [hq]
          linarith
        exact hX ⟨uniform d, hv, hlt⟩
      have hmu := (measure_mono hsub).trans (measure_union_le (μ := sampleLaw d) _ _)
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
  have hbad_tendsto : Tendsto (fun d : ℕ => ((sampleLaw d) {X |
      ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
        (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
          (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hbad
    split_ifs
    · simpa using (part3 δ hδ).add (part1 δ hδ)
    · simpa using (part4 δ hδ).add (part2 δ hδ)
  have hlo : ∀ᶠ d in atTop,
      1 - ((sampleLaw d) {X |
        ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal ≤
      ((sampleLaw d) {X |
        ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal := by
    refine Eventually.of_forall fun d => ?_
    let E : Set (Samples d) := {X | ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
      (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
        (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}
    have huniv : (1 : ℝ) = ((sampleLaw d) Set.univ).toReal := by simp [measure_univ]
    have hcov : Set.univ ⊆ E ∪ Eᶜ := fun X _ => em (X ∈ E)
    have hmu := (measure_mono hcov).trans (measure_union_le (μ := sampleLaw d) E Eᶜ)
    have h1 : (sampleLaw d) Set.univ ≤ (sampleLaw d) E + (sampleLaw d) Eᶜ := hmu
    have h2 : ((sampleLaw d) Set.univ).toReal ≤
        ((sampleLaw d) E).toReal + ((sampleLaw d) Eᶜ).toReal := by
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    have hEc : Eᶜ = {X : Samples d |
        ¬ ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|} := rfl
    rw [hEc] at h2
    dsimp only [E] at h2
    linarith
  have hhi : ∀ᶠ d in atTop,
      ((sampleLaw d) {X |
        ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal ≤ 1 := by
    refine Eventually.of_forall fun d => ?_
    have hle : (sampleLaw d) {X | ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
        (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
          (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by simp [measure_univ])
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans (by simp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hbad_tendsto) tendsto_const_nhds hlo hhi

end MO409564Proof

theorem OMA.solution : type_of% @OMA.S_mo_409564.main :=
  ⟨MO409564Proof.part1, MO409564Proof.part2, MO409564Proof.part3,
    MO409564Proof.part4, MO409564Proof.part5⟩
