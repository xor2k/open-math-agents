import OMAStatements.S_mo_328550
open OMA.S_mo_328550
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
private theorem gram_sample_error {d m : ℕ} (A : Fin d → Fin m → ℝ)
    (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1) (c : ℝ) :
    c - (∑ i, ∑ j, |(∑ k, A i k * A j k) - (if i = j then c else 0)|) ≤
      ∑ k, (∑ i, x i * A i k) ^ 2 := by
  classical
  let E (i j : Fin d) : ℝ := (∑ k, A i k * A j k) - (if i = j then c else 0)
  have hxi (i : Fin d) : |x i| ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun j : Fin d => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hx] at hh
    rw [abs_le]
    constructor <;> nlinarith
  have he (i j : Fin d) : -|E i j| ≤ x i * x j * E i j := by
    have hh := mul_le_mul (mul_le_mul (hxi i) (hxi j) (abs_nonneg _) zero_le_one)
      (le_refl |E i j|) (abs_nonneg _) (by positivity)
    rw [one_mul, ← abs_mul, ← abs_mul] at hh
    simpa only [one_mul] using (abs_le.mp hh).1
  have hh := Finset.sum_le_sum (fun (i : Fin d) (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun (j : Fin d) (_ : j ∈ Finset.univ) => he i j))
  simp only [Finset.sum_neg_distrib] at hh
  have hr : (∑ i : Fin d, ∑ j : Fin d, x i * x j * E i j) =
      (∑ k, (∑ i, x i * A i k) ^ 2) - c := by
    simp only [E, mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin d, ∑ j : Fin d, x i * x j * (if i = j then c else 0)) = c by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp_rw [← pow_two, ← Finset.sum_mul]
      rw [hx, one_mul]]
    congr 1
    calc
      _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d, x i * x j * (A i k * A j k) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, x i * x j * (A i k * A j k) :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hr] at hh
  change c - (∑ i, ∑ j, |E i j|) ≤ _
  linarith

private theorem gram_integral_error {d m : ℕ} (f : Fin d → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) {h : ℝ} (hh : 0 ≤ h)
    (hm : ((m : ℝ) + 1) * h ≤ 1) (c : ℝ) (x : Fin d → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) :
    h * c - (∫ s in (0 : ℝ)..h, ∑ i, ∑ j,
        |(∑ k : Fin m,
          (f i (s + (k.val + 1 : ℝ) * h) - f i (s + k.val * h)) *
          (f j (s + (k.val + 1 : ℝ) * h) - f j (s + k.val * h))) -
          (if i = j then c else 0)|) ≤
      4 * (∫ t in (0 : ℝ)..1, (∑ i, x i * f i t) ^ 2) := by
  classical
  let g (t : ℝ) := ∑ i, x i * f i t
  let A (s : ℝ) (i : Fin d) (k : Fin m) :=
    f i (s + (k.val + 1 : ℝ) * h) - f i (s + k.val * h)
  let e (s : ℝ) := ∑ i, ∑ j, |(∑ k, A s i k * A s j k) - (if i = j then c else 0)|
  have hg : Continuous g := by
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hf i))
  have ha (i : Fin d) (k : Fin m) : Continuous (fun s => A s i k) := by
    exact ((hf i).comp (continuous_id.add continuous_const)).sub
      ((hf i).comp (continuous_id.add continuous_const))
  have he : Continuous e := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_finsetSum _ fun k _ => (ha i k).mul (ha j k)).sub continuous_const).abs
  have hsum (s : ℝ) (k : Fin m) :
      (∑ i, x i * A s i k) =
        g (s + (k.val + 1 : ℝ) * h) - g (s + k.val * h) := by
    simp [A, g, mul_sub, Finset.sum_sub_distrib]
  have hpt (s : ℝ) : c - e s ≤
      ∑ k : Fin m, (2 * g (s + (k.val + 1 : ℝ) * h) ^ 2 +
        2 * g (s + k.val * h) ^ 2) := by
    apply (gram_sample_error (A s) x hx c).trans
    apply Finset.sum_le_sum
    intro k _
    rw [hsum]
    nlinarith [sq_nonneg (g (s + (k.val + 1 : ℝ) * h) + g (s + k.val * h))]
  have hi (a : ℝ) : Continuous (fun s => g (s + a) ^ 2) :=
    (hg.comp (continuous_id.add continuous_const)).pow _
  have hb (a b : ℝ) : Continuous (fun s => 2 * g (s + a) ^ 2 + 2 * g (s + b) ^ 2) :=
    (continuous_const.mul (hi a)).add (continuous_const.mul (hi b))
  have hI := intervalIntegral.integral_mono_on (μ := volume) hh
    ((continuous_const.sub he).intervalIntegrable 0 h)
    ((continuous_finsetSum _ fun (k : Fin m) _ => hb ((k.val + 1 : ℝ) * h)
      (k.val * h)).intervalIntegrable 0 h)
    (fun s _ => hpt s)
  simp only [Pi.sub_apply] at hI
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 h)
    (he.intervalIntegrable 0 h), intervalIntegral.integral_const] at hI
  simp only [sub_zero, smul_eq_mul] at hI
  refine hI.trans ?_
  rw [intervalIntegral.integral_finsetSum]
  · have hpart (a : ℝ) (h0 : 0 ≤ a) (h1 : a + m * h ≤ 1) :
        (∑ k : Fin m, ∫ s in (0 : ℝ)..h, g (s + (a + k.val * h)) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, g t ^ 2 := by
      have hshift (k : Fin m) : (∫ s in (0 : ℝ)..h, g (s + (a + k.val * h)) ^ 2) =
          ∫ t in (a + k.val * h)..(a + (k.val + 1 : ℝ) * h), g t ^ 2 := by
        rw [intervalIntegral.integral_comp_add_right (fun t => g t ^ 2)]
        congr 1 <;> ring
      simp only [hshift]
      have hk (k : ℕ) : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      simp only [hk]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        ∫ t in (a + k * h)..(a + (k + 1 : ℕ) * h), g t ^ 2),
        intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t => g t ^ 2) (a := fun k : ℕ => a + k * h)]
      · simp only [Nat.cast_zero, zero_mul, add_zero]
        exact intervalIntegral.integral_mono_interval h0 (le_add_of_nonneg_right (by positivity)) h1
          (ae_of_all _ fun t => sq_nonneg (g t)) ((hg.pow 2).intervalIntegrable 0 1)
      · intro k _
        exact (hg.pow 2).intervalIntegrable _ _
    have hl := hpart 0 le_rfl (by nlinarith)
    have hu := hpart h hh (by nlinarith)
    simp only [zero_add] at hl
    have hu' : (∑ k : Fin m, ∫ s in (0 : ℝ)..h, g (s + (k.val + 1 : ℝ) * h) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, g t ^ 2 := by
      have heq (k : Fin m) : (k.val + 1 : ℝ) * h = h + k.val * h := by ring
      simpa only [heq] using hu
    have hsplit (k : Fin m) :
        (∫ s in (0 : ℝ)..h, 2 * g (s + (k.val + 1 : ℝ) * h) ^ 2 + 2 * g (s + k.val * h) ^ 2) =
        2 * (∫ s in (0 : ℝ)..h, g (s + (k.val + 1 : ℝ) * h) ^ 2) +
        2 * (∫ s in (0 : ℝ)..h, g (s + k.val * h) ^ 2) := by
      rw [intervalIntegral.integral_add
        (f := fun s => 2 * g (s + (k.val + 1 : ℝ) * h) ^ 2)
        (g := fun s => 2 * g (s + (k.val * h)) ^ 2)
        ((continuous_const.mul (hi ((k.val + 1 : ℝ) * h))).intervalIntegrable 0 h)
        ((continuous_const.mul (hi (k.val * h))).intervalIntegrable 0 h)]
      simp only [intervalIntegral.integral_const_mul]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · intro k _
    exact (hb _ _).intervalIntegrable _ _

private theorem gram_lower_of_rayleigh {Ω : Type} (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (b : ℝ)
    (hb : ∀ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) = 1 →
      b ≤ ∫ t in (0 : ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2) :
    b ≤ leastGramEigenvalue n W ω := by
  classical
  unfold leastGramEigenvalue
  apply le_csInf
  · let x : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨_, x, ?_, rfl⟩
    simp [x, apply_ite (fun y : ℝ => y ^ 2)]
  · rintro r ⟨x, hx, rfl⟩
    exact hb x hx
private theorem gram_statistics {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d q : ℕ} (hq : 0 < q)
    (Z : Fin d → Fin (q ^ 2) → Ω → ℝ)
    (hl : ∀ i k, HasLaw (Z i k) (gaussianReal 0 1) P)
    (hi : ∀ i, iIndepFun (Z i) P)
    (hr : ∀ i j, i ≠ j → IndepFun (fun ω k => Z i k ω) (fun ω k => Z j k ω) P) :
    let C := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1
    let E := fun ω => ∑ i, ∑ j, |(∑ k, Z i k ω * Z j k ω) -
      (if i = j then (q : ℝ) ^ 2 else 0)|
    Integrable E P ∧ ∫ ω, E ω ∂P ≤ (d : ℝ) ^ 2 * q * (1 + C) := by
  classical
  intro C E
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    change ((↑(4 : ℝ≥0) : ENNReal)⁻¹ + (↑(4 : ℝ≥0) : ENNReal)⁻¹) =
      (↑(2 : ℝ≥0) : ENNReal)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    congr 1
    apply NNReal.eq
    push_cast
    norm_num⟩
  let B (i j : Fin d) (k : Fin (q ^ 2)) (ω : Ω) := Z i k ω * Z j k ω
  have hm (i k) : AEMeasurable (Z i k) P := (hl i k).aemeasurable
  have hz (i k) : ∫ ω, Z i k ω ∂P = 0 := by
    simpa only [Function.comp_apply, id_eq, integral_id_gaussianReal] using
      (hl i k).integral_comp (f := id) measurable_id.aestronglyMeasurable
  have hs (i k) : ∫ ω, (Z i k ω - 0) ^ 2 ∂P = 1 := by
    rw [← hz i k, ← variance_eq_integral (hm i k), (hl i k).variance_eq,
      variance_id_gaussianReal]
    norm_num
  have h4 (i k) : ∫ ω, Z i k ω ^ 4 ∂P = C :=
    (hl i k).integral_comp ((continuous_id.pow 4).aestronglyMeasurable)
  have hp (i k) : MemLp (Z i k) 4 P := by
    have hh := memLp_id_gaussianReal (μ := 0) (v := 1) 4
    rw [← (hl i k).map_eq] at hh
    exact hh.comp_of_map (hm i k)
  have hpB (i j k) : MemLp (B i j k) 2 P := (hp j k).mul' (hp i k)
  have hfac (i j : Fin d) (hne : i ≠ j) (F G : (Fin (q ^ 2) → ℝ) → ℝ)
      (hF : Measurable F) (hG : Measurable G)
      (hFa : AEMeasurable (fun ω => F (fun k => Z i k ω)) P)
      (hGa : AEMeasurable (fun ω => G (fun k => Z j k ω)) P) :
      ∫ ω, F (fun k => Z i k ω) * G (fun k => Z j k ω) ∂P =
        (∫ ω, F (fun k => Z i k ω) ∂P) * ∫ ω, G (fun k => Z j k ω) ∂P :=
    ((hr i j hne).comp hF hG).integral_mul_eq_mul_integral
      hFa.aestronglyMeasurable hGa.aestronglyMeasurable
  have hmean (i j k) : ∫ ω, B i j k ω ∂P = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simpa [B, pow_two] using hs i k
    · rw [if_neg h]
      change (∫ ω, Z i k ω * Z j k ω ∂P) = 0
      rw [hfac i j h (fun a => a k) (fun a => a k) (measurable_pi_apply k)
        (measurable_pi_apply k) (hm i k) (hm j k), hz, zero_mul]
  have hcov (i j) (k l : Fin (q ^ 2)) (hne : k ≠ l) :
      cov[B i j k, B i j l; P] = 0 := by
    by_cases h : i = j
    · subst j
      exact (((hi i).indepFun hne).comp (measurable_id.mul measurable_id)
        (measurable_id.mul measurable_id)).covariance_eq_zero (hpB i i k) (hpB i i l)
    · rw [covariance_eq_sub (hpB i j k) (hpB i j l), hmean, hmean, if_neg h]
      have hzero : (∫ ω, Z i k ω * Z i l ω ∂P) = 0 := by
        rw [show (∫ ω, Z i k ω * Z i l ω ∂P) = _ from
          ((hi i).indepFun hne).integral_mul_eq_mul_integral
            (hm i k).aestronglyMeasurable (hm i l).aestronglyMeasurable, hz, zero_mul]
      have heq : (fun ω => (B i j k * B i j l) ω) =
          fun ω => (Z i k ω * Z i l ω) * (Z j k ω * Z j l ω) := by
        funext ω
        simp only [Pi.mul_apply, B]
        ring
      rw [heq, hfac i j h (fun a => a k * a l) (fun a => a k * a l)
        ((measurable_pi_apply k).mul (measurable_pi_apply l))
        ((measurable_pi_apply k).mul (measurable_pi_apply l))
        ((hm i k).mul (hm i l)) ((hm j k).mul (hm j l)), hzero]
      ring
  have hv (i j k) : Var[B i j k; P] ≤ C := by
    apply (variance_le_expectation_sq (hpB i j k).aestronglyMeasurable).trans
    have hInt (i) : Integrable (fun ω => Z i k ω ^ 4) P := by
      have hh : MemLp (fun ω => B i i k ω * B i i k ω) 1 P :=
        (hpB i i k).mul' (hpB i i k)
      simpa only [B, pow_succ, pow_zero, one_mul, mul_assoc] using hh.integrable le_rfl
    calc
      _ ≤ ∫ ω, (Z i k ω ^ 4 + Z j k ω ^ 4) / 2 ∂P := by
        apply integral_mono
        · exact ((hpB i j k).mul' (hpB i j k) :
            MemLp (fun ω => B i j k ω * B i j k ω) 1 P).integrable le_rfl |>.congr
              (ae_of_all _ fun ω => by simp [pow_two])
        · exact ((hInt i).add (hInt j)).div_const _
        · intro ω
          simp only [Pi.pow_apply, B]
          nlinarith [sq_nonneg (Z i k ω ^ 2 - Z j k ω ^ 2)]
      _ = C := by rw [integral_div, integral_add (hInt i) (hInt j), h4, h4]; ring
  let S (i j : Fin d) : Ω → ℝ := ∑ k, B i j k
  let D (i j : Fin d) (ω : Ω) := S i j ω - (if i = j then (q : ℝ) ^ 2 else 0)
  have hSp (i j) : MemLp (S i j) 2 P := by
    have he : S i j = fun ω => ∑ k, B i j k ω := by
      funext ω
      simp only [S, Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum _ fun k _ => hpB i j k
  have hSm (i j) : ∫ ω, S i j ω ∂P = if i = j then (q : ℝ) ^ 2 else 0 := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun k _ => (hpB i j k).integrable (by norm_num))]
    simp_rw [hmean]
    split <;> simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow]
  have hDp (i j) : MemLp (D i j) 2 P := (hSp i j).sub (memLp_const _)
  have hDs (i j) : (∫ ω, D i j ω ^ 2 ∂P) ≤ (q : ℝ) ^ 2 * C := by
    change (∫ ω, (S i j ω - _) ^ 2 ∂P) ≤ _
    rw [← hSm, ← variance_eq_integral (hSp i j).aemeasurable, variance_sum (fun k => hpB i j k)]
    calc
      _ = ∑ k, Var[B i j k; P] := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single k]
        · exact covariance_self (hpB i j k).aemeasurable
        · intro l _ hlk
          exact hcov i j k l (Ne.symm hlk)
        · simp
      _ ≤ _ := by
        simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow] using
          (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hv i j k))
  have hAbs (i j) : Integrable (fun ω => |D i j ω|) P :=
    ((hDp i j).integrable (by norm_num)).abs
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hBd (i j) : ∫ ω, |D i j ω| ∂P ≤ q * (1 + C) := by
    have hSq : Integrable (fun ω => D i j ω ^ 2) P := by
      simpa only [pow_two] using ((hDp i j).mul' (hDp i j) :
        MemLp (fun ω => D i j ω * D i j ω) 1 P).integrable le_rfl
    calc
      _ ≤ ∫ ω, (q : ℝ) + D i j ω ^ 2 / q ∂P := by
        apply integral_mono (hAbs i j) ((integrable_const _).add (hSq.div_const _))
        intro ω
        have hh : |D i j ω| - q ≤ D i j ω ^ 2 / q := by
          apply (le_div_iff₀ hqR).mpr
          rw [← sq_abs (D i j ω)]
          nlinarith [sq_nonneg (|D i j ω| - (q : ℝ) / 2), sq_nonneg (q : ℝ)]
        change |D i j ω| ≤ (q : ℝ) + D i j ω ^ 2 / q
        linarith
      _ = (q : ℝ) + (∫ ω, D i j ω ^ 2 ∂P) / q := by
        rw [integral_add (integrable_const _) (hSq.div_const _), integral_div, integral_const]
        simp
      _ ≤ _ := by
        have h := (div_le_iff₀ hqR).mpr (show (∫ ω, D i j ω ^ 2 ∂P) ≤
          ((q : ℝ) * C) * q by convert hDs i j using 1 <;> ring)
        linarith
  have heq : E = fun ω => ∑ i, ∑ j, |D i j ω| := by
    funext ω
    simp only [E, D, S, Finset.sum_apply, B]
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hAbs i j)), ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hAbs i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hAbs _ j)]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (q : ℝ) * (1 + C) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBd i j
    _ = _ := by simp [nsmul_eq_mul]; ring
private theorem gram_joint {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ) [SFinite ν] (f : ℝ → Ω → ℝ)
    (hm : ∀ t, AEMeasurable (f t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (g : ℝ → ℝ) (hg : Measurable g) :
    AEMeasurable (fun z : Ω × ℝ => f (g z.2) z.1) (P.prod ν) := by
  let u (k : ℕ) (s : ℝ) : ℤ := ⌊g s * ((k : ℝ) + 1)⌋
  let v (k : ℕ) (j : ℤ) := (j : ℝ) / ((k : ℝ) + 1)
  have hu (k) : Measurable (u k) := Int.measurable_floor.comp (hg.mul_const _)
  have hv (s : ℝ) : Tendsto (fun k => v k (u k s)) atTop (𝓝 (g s)) := by
    have hh : ∀ k : ℕ, v k (u k s) ≤ g s := by
      intro k
      exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hl : ∀ k : ℕ, g s - 1 / ((k : ℝ) + 1) ≤ v k (u k s) := by
      intro k
      apply (le_div_iff₀ (by positivity)).mpr
      have h := (Int.lt_floor_add_one (g s * ((k : ℝ) + 1))).le
      change _ ≤ (↑⌊g s * ((k : ℝ) + 1)⌋ : ℝ)
      have hh : (g s - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) =
          g s * ((k : ℝ) + 1) - 1 := by field_simp
      rw [hh]
      linarith
    have ht : Tendsto (fun k : ℕ => g s - 1 / ((k : ℝ) + 1)) atTop (𝓝 (g s)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (f := atTop) (x := g s)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hl hh
  have hf : Measure.QuasiMeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod ν) P :=
    Measure.quasiMeasurePreserving_fst
  apply aemeasurable_of_tendsto_metrizable_ae (f := fun k (z : Ω × ℝ) =>
    f (v k (u k z.2)) z.1) atTop
  · intro k
    let F (z : Ω × ℝ) := (hm (v k (u k z.2))).mk (f (v k (u k z.2))) z.1
    have hF : Measurable F := by
      intro s hs
      have he : F ⁻¹' s = ⋃ j : ℤ, (fun z : Ω × ℝ => u k z.2) ⁻¹' {j} ∩
          (fun z : Ω × ℝ => (hm (v k j)).mk (f (v k j)) z.1) ⁻¹' s := by
        ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · intro hz
          exact ⟨u k z.2, rfl, hz⟩
        · rintro ⟨j, hj, hz⟩
          simpa only [F, hj] using hz
      rw [he]
      exact MeasurableSet.iUnion fun j => ((hu k).comp measurable_snd (measurableSet_singleton j)).inter
        (((hm (v k j)).measurable_mk.comp measurable_fst) hs)
    apply hF.aemeasurable.congr
    have hae : ∀ᵐ ω ∂P, ∀ j : ℤ, f (v k j) ω = (hm (v k j)).mk (f (v k j)) ω :=
      ae_all_iff.mpr fun j => (hm (v k j)).ae_eq_mk
    filter_upwards [hf.ae hae] with z hz
    exact (hz (u k z.2)).symm
  · filter_upwards [hf.ae hc] with z hz
    exact (hz.tendsto (g z.2)).comp (hv z.2)

private theorem gram_probability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℕ → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i, IsBrownianReal (W i) P)
    (hI : iIndepFun (fun i ω t => W i t ω) P)
    (n q : ℕ) (hq : 0 < q) :
    let C := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1
    let h : ℝ := 1 / (4 * (q : ℝ) ^ 2)
    1 - 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + C) / q ≤
      P.real {ω | h / 32 ≤ leastGramEigenvalue n W ω} := by
  classical
  intro C h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : 0 < h := by dsimp [h]; positivity
  have hqeq : h * (q : ℝ) ^ 2 = 1 / 4 := by
    dsimp [h]
    field_simp
  have hscale : h * (2 * (q : ℝ)) ^ 2 = 1 := by nlinarith
  have hmesh : (((q ^ 2 : ℕ) : ℝ) + 1) * h ≤ 1 := by
    push_cast
    have hh' : h ≤ 1 / 4 := by
      dsimp [h]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    nlinarith
  let t (s : ℝ) (k : ℕ) : ℝ≥0 := (s + (k : ℝ) * h).toNNReal
  let Z (s : ℝ) (i : Fin (n + 1)) (k : Fin (q ^ 2)) (ω : Ω) :=
    (2 * (q : ℝ)) * (W i.val (t s (k.val + 1)) ω - W i.val (t s k.val) ω)
  let E (s : ℝ) (ω : Ω) := ∑ i, ∑ j, |(∑ k, Z s i k ω * Z s j k ω) -
      (if i = j then (q : ℝ) ^ 2 else 0)|
  have hE0 (s ω) : 0 ≤ E s ω := by dsimp [E]; positivity
  have hstats (s : ℝ) (hs : 0 ≤ s) : Integrable (E s) P ∧
      ∫ ω, E s ω ∂P ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * q * (1 + C) := by
    apply gram_statistics P hq (Z s)
    · intro i k
      let a := t s (k.val + 1)
      let b := t s k.val
      have hvar : nndist (a : ℝ) (b : ℝ) = Real.toNNReal h := by
        apply NNReal.eq
        change dist (a : ℝ) (b : ℝ) = ↑h.toNNReal
        rw [Real.dist_eq]
        dsimp [a, b, t]
        rw [max_eq_left (show 0 ≤ s + (↑(k.val + 1) : ℝ) * h by positivity),
          max_eq_left (show 0 ≤ s + (k.val : ℝ) * h by positivity), max_eq_left hh.le]
        push_cast
        rw [show s + ((k.val : ℝ) + 1) * h - (s + k.val * h) = h by ring, abs_of_pos hh]
      have hL := (hW i.val).toIsPreBrownianReal.hasLaw_sub a b
      change HasLaw (W i.val a - W i.val b) (gaussianReal 0 (nndist (a : ℝ) (b : ℝ))) P at hL
      rw [hvar] at hL
      have hL' : HasLaw (fun x : ℝ => (2 * (q : ℝ)) * x) (gaussianReal 0 1)
          (gaussianReal 0 h.toNNReal) := by
        refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
        rw [gaussianReal_map_const_mul, mul_zero]
        congr 1
        apply NNReal.eq
        simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ hh.le]
        linarith
      exact hL'.comp hL
    · intro i
      have ht : Monotone (fun k : Fin (q ^ 2 + 1) => t s k.val) := by
        intro j k hjk
        exact Real.toNNReal_le_toNNReal (by gcongr; exact_mod_cast hjk)
      have hi := (hW i.val).toIsPreBrownianReal.hasIndepIncrements (q ^ 2) _ ht
      exact hi.comp (fun _ x => (2 * (q : ℝ)) * x)
        (fun _ => measurable_const.mul measurable_id)
    · intro i j hij
      have hij' : i.val ≠ j.val := fun he => hij (Fin.ext he)
      let G (f : ℝ≥0 → ℝ) (k : Fin (q ^ 2)) :=
        (2 * (q : ℝ)) * (f (t s (k.val + 1)) - f (t s k.val))
      have hG : Measurable G := measurable_pi_lambda _ fun k =>
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
      exact (hI.indepFun hij').comp hG hG
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 h)
  let F (ω : Ω) := ∫⁻ s, ENNReal.ofReal (E s ω) ∂ν
  have hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t : ℝ => W i t.toNNReal ω) :=
    ae_all_iff.mpr fun i => (hW i).cont.mono fun ω hc => hc.comp continuous_real_toNNReal
  have hjoint : AEMeasurable (fun z : Ω × ℝ => ENNReal.ofReal (E z.2 z.1)) (P.prod ν) := by
    have hz (i : Fin (n + 1)) (k : Fin (q ^ 2)) :
        AEMeasurable (fun z : Ω × ℝ => Z z.2 i k z.1) (P.prod ν) := by
      have hf (a : ℝ) := gram_joint P ν (fun t => W i.val t.toNNReal)
        (fun t => (hW i.val).toIsPreBrownianReal.aemeasurable t.toNNReal)
        (hc.mono fun ω hω => hω i.val) (fun s => s + a) (measurable_id.add_const a)
      have ha := ((hf (((k.val : ℝ) + 1) * h)).sub (hf (k.val * h))).const_mul
        (2 * (q : ℝ))
      have he : (fun z : Ω × ℝ => Z z.2 i k z.1) = fun z =>
          (2 * (q : ℝ)) * ((fun z : Ω × ℝ =>
            W i.val (z.2 + ((k.val : ℝ) + 1) * h).toNNReal z.1) -
            (fun z : Ω × ℝ => W i.val (z.2 + k.val * h).toNNReal z.1)) z := by
        funext z
        simp only [Z, t, Nat.cast_add, Nat.cast_one, Pi.sub_apply]
      rw [he]
      exact ha
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    have hSum {ι : Type} [Fintype ι] (g : ι → Ω × ℝ → ℝ)
        (hg : ∀ i, AEMeasurable (g i) (P.prod ν)) :
        AEMeasurable (fun z => ∑ i, g i z) (P.prod ν) := by
      have hh := Finset.aemeasurable_sum Finset.univ (fun i _ => hg i)
      convert hh using 1
      funext z
      simp only [Finset.sum_apply]
    unfold E
    apply hSum
    intro i
    apply hSum
    intro j
    have hm := hSum (fun k z => Z z.2 i k z.1 * Z z.2 j k z.1)
      (fun k => (hz i k).mul (hz j k))
    exact (hm.sub aemeasurable_const).abs
  have hF : AEMeasurable F P := hjoint.lintegral_prod_right'
  let K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * q * (1 + C)
  have hC : 0 ≤ C := integral_nonneg (fun _ => by positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hFint : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (h * K) := by
    change (∫⁻ ω, ∫⁻ s, ENNReal.ofReal (E s ω) ∂ν ∂P) ≤ _
    rw [lintegral_lintegral_swap (f := fun ω s => ENNReal.ofReal (E s ω)) hjoint]
    calc
      _ ≤ ∫⁻ _s, ENNReal.ofReal K ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc 0 h) measurableSet_Ioc]
          with s hs
        have hstat := hstats s hs.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hstat.1 (ae_of_all _ (hE0 s))]
        exact ENNReal.ofReal_le_ofReal hstat.2
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hh.le, mul_comm]
  let B : Set Ω := {ω | ENNReal.ofReal (h * (q : ℝ) ^ 2 / 2) ≤ F ω}
  have htpos : 0 < h * (q : ℝ) ^ 2 / 2 := by positivity
  have hB : P.real B ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + C) / q := by
    have hbound := (meas_ge_le_lintegral_div (ε := ENNReal.ofReal (h * (q : ℝ) ^ 2 / 2)) hF
      (by simp [htpos]) ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div hFint le_rfl)
    have hfin : ENNReal.ofReal (h * K) / ENNReal.ofReal (h * (q : ℝ) ^ 2 / 2) ≠ ⊤ := by
      exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simp [htpos])
    have hh' := (ENNReal.toReal_le_toReal (measure_ne_top P B) hfin).mpr hbound
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal htpos.le] at hh'
    have hEq : h * K / (h * (q : ℝ) ^ 2 / 2) =
        2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + C) / q := by
      dsimp only [K]
      field_simp
      <;> ring
    rw [hEq] at hh'
    exact hh'
  let A : Set Ω := {ω | h / 32 ≤ leastGramEigenvalue n W ω}
  have hgood : ∀ᵐ ω ∂P, ω ∈ Aᶜ → ω ∈ B := by
    filter_upwards [hc] with ω hω
    contrapose!
    intro hbad
    rw [Set.notMem_compl_iff]
    change h / 32 ≤ leastGramEigenvalue n W ω
    apply gram_lower_of_rayleigh
    intro x hx
    let f (i : Fin (n + 1)) (s : ℝ) := W i.val s.toNNReal ω
    let Y (s : ℝ) (i : Fin (n + 1)) (k : Fin (q ^ 2)) :=
      f i (s + (k.val + 1 : ℝ) * h) - f i (s + k.val * h)
    have hY (s i k) : Z s i k ω = (2 * (q : ℝ)) * Y s i k := by
      simp only [Z, Y, f, t, Nat.cast_add, Nat.cast_one]
    have heq (s : ℝ) :
        (∑ i, ∑ j, |(∑ k, Y s i k * Y s j k) - (if i = j then (1/4 : ℝ) else 0)|) =
          h * E s ω := by
      unfold E
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = |h * ((∑ k, Z s i k ω * Z s j k ω) -
            (if i = j then (q : ℝ) ^ 2 else 0))| := ?_
        _ = _ := by rw [abs_mul, abs_of_pos hh]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        rw [hY, hY]
        symm
        calc
          _ = (h * (2 * (q : ℝ)) ^ 2) * (Y s i k * Y s j k) := by ring
          _ = _ := by rw [hscale, one_mul]
      · split <;> simp_all
    have hec : Continuous (fun s => E s ω) := by
      have hz (i k) : Continuous (fun s => Z s i k ω) := by
        simp only [hY, Y, f]
        exact continuous_const.mul (((hω i.val).comp (continuous_id.add continuous_const)).sub
          ((hω i.val).comp (continuous_id.add continuous_const)))
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_finsetSum _ fun k _ => (hz i k).mul (hz j k)).sub continuous_const).abs
    have hex : (∫ s in (0 : ℝ)..h, E s ω) < h * (q : ℝ) ^ 2 / 2 := by
      have he := (hec.intervalIntegrable (μ := volume) 0 h).1
      rw [intervalIntegral.integral_of_le hh.le]
      have hEq := ofReal_integral_eq_lintegral_ofReal (μ := ν) (f := fun s => E s ω)
        (show Integrable (fun s => E s ω) ν from he) (ae_of_all _ fun s => hE0 s ω)
      change ¬ ENNReal.ofReal (h * (q : ℝ) ^ 2 / 2) ≤ F ω at hbad
      have hh' := lt_of_not_ge hbad
      change (∫⁻ s, ENNReal.ofReal (E s ω) ∂ν) < _ at hh'
      rw [← hEq] at hh'
      exact (ENNReal.ofReal_lt_ofReal_iff htpos).mp hh'
    have hb := gram_integral_error f (fun i => hω i.val) hh.le hmesh (1/4) x hx
    change h * (1/4) - (∫ s in (0 : ℝ)..h,
      ∑ i, ∑ j, |(∑ k, Y s i k * Y s j k) - (if i = j then (1/4 : ℝ) else 0)|) ≤ _ at hb
    simp_rw [heq, intervalIntegral.integral_const_mul] at hb
    rw [hqeq] at hex
    have hh' := mul_lt_mul_of_pos_left hex hh
    change h / 32 ≤ ∫ t in (0 : ℝ)..1, (∑ i, x i * f i t) ^ 2
    linarith
  have hcomp : P Aᶜ ≤ P B := measure_mono_ae hgood
  have hsum : (1 : ENNReal) ≤ P A + P B := by
    calc
      1 = P (A ∪ Aᶜ) := by simp
      _ ≤ P A + P Aᶜ := measure_union_le _ _
      _ ≤ _ := add_le_add_right hcomp _
  have hsum' := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩)).mpr hsum
  rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B), ENNReal.toReal_one] at hsum'
  change 1 ≤ P.real A + P.real B at hsum'
  change _ ≤ P.real A
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_328550.main := by
  refine ⟨7, by norm_num, ?_⟩
  intro Ω _ P _ W hW hI ε hε
  classical
  have he (n : ℕ) : ((↑(n + 1) : ℝ) ^ (7 : ℝ)) = ((↑(n + 1) : ℝ) ^ (7 : ℕ)) :=
    Real.rpow_natCast _ _
  let C := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1
  have hC : 0 ≤ C := integral_nonneg (fun _ => by positivity)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (max (128 * ε) (2 * (1 + C) / (1 - r)))
    filter_upwards [eventually_ge_atTop N] with n hn
    let d : ℝ := ((n + 1 : ℕ) : ℝ)
    let q : ℕ := (n + 1) ^ 3
    have hq : 0 < q := by dsimp [q]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hqr : (q : ℝ) = d ^ 3 := by simp [q, d]
    have hNd : (N : ℝ) ≤ d := by
      dsimp [d]
      exact_mod_cast (hn.trans (Nat.le_succ n))
    have hεd : 128 * ε < d := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNd
    have hrd : 2 * (1 + C) / (1 - r) < d :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNd
    have hprob := gram_probability P W hW hI n q hq
    change 1 - 2 * d ^ 2 * (1 + C) / (q : ℝ) ≤
      P.real {ω | 1 / (4 * (q : ℝ) ^ 2) / 32 ≤ leastGramEigenvalue n W ω} at hprob
    have hlt : r < 1 - 2 * d ^ 2 * (1 + C) / (q : ℝ) := by
      rw [hqr]
      have h := (div_lt_iff₀ (by linarith : 0 < 1 - r)).mp hrd
      have hh : 2 * d ^ 2 * (1 + C) / d ^ 3 = 2 * (1 + C) / d := by
        field_simp
      rw [hh]
      have hh' := (div_lt_iff₀ hd).mpr (show 2 * (1 + C) < (1-r) * d by linarith)
      linarith
    apply (hlt.trans_le hprob).trans_le
    apply measureReal_mono _ (measure_ne_top P _)
    intro ω hω
    change 1 / (4 * (q : ℝ) ^ 2) / 32 ≤ leastGramEigenvalue n W ω at hω
    change ε < ((↑(n+1) : ℝ) ^ (7 : ℝ)) * leastGramEigenvalue n W ω
    rw [he]
    change ε < d ^ 7 * leastGramEigenvalue n W ω
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hω (by positivity))
    rw [hqr]
    have heq : d ^ 7 * (1 / (4 * (d ^ 3) ^ 2) / 32) = d / 128 := by
      field_simp <;> norm_num
    rw [heq]
    linarith
  · intro r hr
    exact Filter.Eventually.of_forall fun _ => lt_of_le_of_lt measureReal_le_one hr
