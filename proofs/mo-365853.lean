import OMAStatements.S_mo_365853

open Set MeasureTheory Filter OMA.S_mo_365853
open scoped BigOperators Topology

namespace OMA.S_mo_365853

private theorem encode_step {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (m : Mark ι Z) (i : ι) :
    encode (step rates x m i) = encode (x i) + increment rates encode x m i := by
  by_cases ha : accepts rates x m
  · by_cases hi : i = m.index
    · subst i
      simp [step, increment, ha]
    · simp [step, increment, ha, hi, Function.update_of_ne]
  · simp [step, increment, ha]

private theorem encode_fold {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (ms : List (Mark ι Z)) (i : ι) :
    encode (ms.foldl (step rates) x i) = encode (x i) + jumpSum rates encode i x ms := by
  induction ms generalizing x with
  | nil => simp [jumpSum]
  | cons m ms ih =>
    rw [List.foldl_cons, jumpSum, ih, encode_step rates encode x m i, add_assoc]

private theorem follows_iff_fold {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (hinj : Function.Injective encode)
    (x y : ι → Z) (ms : List (Mark ι Z)) :
    follows rates encode ms x y ↔ ms.foldl (step rates) x = y := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [follows, List.foldl_cons]
    constructor
    · rintro ⟨next, hnext, hrest⟩
      have heq : next = step rates x m :=
        funext fun i => hinj ((hnext i).trans (encode_step rates encode x m i).symm)
      subst next
      exact (ih _).mp hrest
    · intro h
      exact ⟨step rates x m, encode_step rates encode x m, (ih _).mpr h⟩

private theorem height_integral {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ) (i : ι) (j : Z)
    (hr : 0 ≤ rates t (x i) j (empirical x)) (hM : rates t (x i) j (empirical x) ≤ M) :
    (∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
      rates t (x i) j (empirical x) * (f (Function.update x i j) - f x) := by
  classical
  by_cases hsite : x i = j
  · subst j
    simp [step, accepts, Function.update_eq_self]
  · let r := rates t (x i) j (empirical x)
    let c := f (Function.update x i j) - f x
    have hfun : (fun u : ℝ => f (step rates x ⟨t, i, j, u⟩) - f x) =
        (Ico 0 r).indicator (fun _ => c) := by
      funext u
      have ha : accepts rates x ⟨t, i, j, u⟩ ↔ u ∈ Ico 0 r := by
        simp [accepts, hsite, r]
      rw [step, ha]
      by_cases hu : u ∈ Ico 0 r <;> simp [hu, c]
    change (∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) = r * c
    rw [hfun, integral_indicator measurableSet_Ico,
      Measure.restrict_restrict_of_subset (Ico_subset_Ico_right hM), setIntegral_const]
    simp [Measure.real, Real.volume_Ico, r, hr]

/-- The exponential-series normalization is as in `proofs/mo-261484.lean`.
Averaging at `r` and `-r` cancels the odd terms. -/
private theorem even_poisson_mass (r : ℝ) :
    evenPoissonMass r = (1 + Real.exp (-2 * r)) / 2 := by
  have hexp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  have hterm (k : ℕ) :
      Real.exp (-r) / 2 * (r ^ k / (k.factorial : ℝ) + (-r) ^ k / (k.factorial : ℝ)) =
        if Even k then poissonWeight r k else 0 := by
    rcases Nat.even_or_odd k with he | ho
    · rw [if_pos he, he.neg_pow, poissonWeight]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), Odd.neg_pow ho, neg_div, add_neg_cancel, mul_zero]
  have hsum : HasSum (fun k : ℕ => if Even k then poissonWeight r k else 0)
      (Real.exp (-r) / 2 * (Real.exp r + Real.exp (-r))) := by
    simpa only [hterm] using ((hexp r).add (hexp (-r))).mul_left (Real.exp (-r) / 2)
  have h₁ : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₂ : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [evenPoissonMass, hsum.tsum_eq]
  calc
    _ = (Real.exp (-r) * Real.exp r + Real.exp (-r) * Real.exp (-r)) / 2 := by ring
    _ = _ := by rw [h₁, h₂]

private theorem empirical_three_step (x : Bool → Fin 4) (m : Mark Bool (Fin 4)) :
    empirical (step exampleRates x m) 3 = empirical x 3 := by
  classical
  by_cases ha : accepts exampleRates x m
  · have hmove : (x m.index = 0 ∧ m.target = 1) ∨ (x m.index = 1 ∧ m.target = 0) := by
      by_contra hn
      have hz : exampleRates m.time (x m.index) m.target (empirical x) = 0 := by
        simp [exampleRates, hn]
      have hlt := ha.2.2
      rw [hz] at hlt
      exact (not_lt_of_ge ha.2.1) hlt
    have hsites : x m.index ≠ 3 ∧ m.target ≠ 3 := by
      rcases hmove with ⟨ho, ht⟩ | ⟨ho, ht⟩ <;> rw [ho, ht] <;> decide
    simp only [step, if_pos ha, empirical]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i = m.index
    · subst i
      simp [hsites.1, hsites.2]
    · rw [Function.update_of_ne hi]
  · simp [step, ha]

private theorem empirical_three_fold (x : Bool → Fin 4) (ms : List (Mark Bool (Fin 4))) :
    empirical (ms.foldl (step exampleRates) x) 3 = empirical x 3 := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => rw [List.foldl_cons, ih, empirical_three_step]

private theorem example_configuration_rates (t : ℝ) (state fast : Bool) :
    exampleRates t (exampleConfiguration state fast false)
      (exampleConfiguration (!state) fast false) (empirical (exampleConfiguration state fast)) =
        latentRate fast ∧
      (∀ j, exampleRates t (exampleConfiguration state fast true) j
        (empirical (exampleConfiguration state fast)) = 0) := by
  have hc : empirical (exampleConfiguration state fast) 3 = 1 ↔ fast = true := by
    cases state <;> cases fast <;> decide
  constructor
  · cases state <;> cases fast <;> simp [exampleConfiguration, exampleRates, hc]
  · intro j
    cases fast <;> simp [exampleConfiguration, exampleRates]

private theorem even_mass_at_latent_rate (fast : Bool) :
    evenPoissonMass (latentRate fast) = if fast then (2 / 3 : ℝ) else 3 / 4 := by
  have harg : -2 * latentRate fast = -Real.log (if fast then 3 else 2) := by
    unfold latentRate
    ring
  have hpos : 0 < (if fast then 3 else 2 : ℝ) := by
    cases fast <;> norm_num
  rw [even_poisson_mass, harg, Real.exp_neg, Real.exp_log hpos]
  cases fast <;> norm_num

private theorem history_masses :
    twoStepMass false = 145 / 288 ∧ twoStepMass true = 25 / 288 ∧
      threeStepMass false = 499 / 3456 ∧ threeStepMass true = 91 / 3456 := by
  norm_num [twoStepMass, threeStepMass, Fintype.sum_bool, transition, even_mass_at_latent_rate]

private theorem two_step_pos (b : Bool) : 0 < twoStepMass b := by
  obtain ⟨hf, ht, _, _⟩ := history_masses
  cases b <;> norm_num [hf, ht]

private theorem conditional_exit_values :
    conditionalExit false = 499 / 1740 ∧ conditionalExit true = 91 / 300 ∧
      conditionalExit false ≠ conditionalExit true := by
  obtain ⟨h₂f, h₂t, h₃f, h₃t⟩ := history_masses
  norm_num [conditionalExit, h₂f, h₂t, h₃f, h₃t]

private theorem history_cross_ne :
    threeStepMass false * twoStepMass true ≠ threeStepMass true * twoStepMass false := by
  obtain ⟨h₂f, h₂t, h₃f, h₃t⟩ := history_masses
  norm_num [h₂f, h₂t, h₃f, h₃t]

private theorem no_common_exit {u v : Bool → ℝ}
    (h : v false * u true ≠ v true * u false) :
    ¬ ∃ p : ℝ, ∀ b : Bool, v b = u b * p := by
  rintro ⟨p, hp⟩
  apply h
  rw [hp false, hp true]
  ring

private theorem perturbed_rates_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ)
    (i j : Fin 4) (hij : i ≠ j) (h : Fin 4 → ℕ) :
    0 < perturbedRates δ t i j h := by
  rw [perturbedRates, if_neg hij]
  refine add_pos_of_nonneg_of_pos ?_ hδ
  unfold exampleRates
  split
  · unfold latentRate
    refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
    split <;> norm_num
  · exact le_rfl

/-- The two histories exclude a common exit probability whenever their cross products differ.
Positivity of the history masses and nonvanishing of the difference are open conditions. -/
private theorem stable_obstruction (two three : ℝ → Bool → ℝ)
    (htwo : ∀ b, ContinuousAt (fun ε => two ε b) 0)
    (hthree : ∀ b, ContinuousAt (fun ε => three ε b) 0)
    (htwo₀ : two 0 = twoStepMass) (hthree₀ : three 0 = threeStepMass) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      (∀ b, 0 < two ε b) ∧ (¬ ∃ p : ℝ, ∀ b, three ε b = two ε b * p) := by
  let cross (ε : ℝ) := three ε false * two ε true - three ε true * two ε false
  have hcross : ContinuousAt cross 0 :=
    ((hthree false).mul (htwo true)).sub ((hthree true).mul (htwo false))
  have hcross₀ : cross 0 ≠ 0 := by
    simpa [cross, htwo₀, hthree₀, sub_ne_zero] using history_cross_ne
  have hpos (b : Bool) : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < two ε b := by
    refine (htwo b).tendsto.eventually_const_lt ?_
    rw [htwo₀]
    exact two_step_pos b
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ b, 0 < two ε b) ∧ cross ε ≠ 0 := by
    filter_upwards [hpos false, hpos true, hcross.eventually_ne hcross₀] with ε hf ht hd
    exact ⟨fun b => by cases b <;> assumption, hd⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  have hdist : dist ε 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2
  obtain ⟨hp, hd⟩ := hball hdist
  exact ⟨hp, no_common_exit (sub_ne_zero.mp hd)⟩

end OMA.S_mo_365853

theorem OMA.solution : type_of% @OMA.S_mo_365853.main := by
  refine ⟨?_, ?_, ?_, ?_, even_poisson_mass, empirical_three_fold, example_configuration_rates,
    two_step_pos, conditional_exit_values, no_common_exit history_cross_ne, perturbed_rates_pos,
    stable_obstruction⟩
  · intro ι Z _ _ _ rates encode x ms i
    exact encode_fold rates encode x ms i
  · intro ι Z _ _ _ rates encode hinj x y ms
    exact follows_iff_fold rates encode hinj x y ms
  · intro ι Z _ _ _ rates x f t M i j hr hM
    exact height_integral rates x f t M i j hr hM
  · intro ι Z _ _ _ _ rates x f t M hr hM
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      height_integral rates x f t M i j (hr i j) (hM i j)
