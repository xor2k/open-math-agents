import OMAStatements.S_arxiv_1911_06943

/-!
For the independent-disorder assertion of Gamarnik and Jagannath, Conjecture 3.2,
take a binary ground state of the normalized sum of the two tensors. Its energy
under the independent normalized difference is conditionally Gaussian. A second
moment estimate gives an inverse-polynomial lower bound for the probability that
this spin meets both energy thresholds at `δ = 1/2`.
-/

open OMA.S_arxiv_1911_06943 MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace OMA.S_arxiv_1911_06943

noncomputable section

private abbrev gaussianPi (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

private lemma charFunDual_gaussianReal_zero (v : ℝ≥0) (L : ℝ →L[ℝ] ℝ) :
    charFunDual (gaussianReal 0 v) L = Complex.exp (-(v : ℂ) * (L 1 : ℂ) ^ 2 / 2) := by
  have hl : ∀ x : ℝ, L x = L 1 * x := by
    intro x
    simpa [mul_comm] using L.map_smul x (1 : ℝ)
  have hL : (L : ℝ → ℝ) = fun x ↦ L 1 * x := funext hl
  rw [charFunDual_eq_charFun_map_one, hL, gaussianReal_map_const_mul, charFun_gaussianReal]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, one_pow, mul_one]
  congr 1
  ring

private lemma charFunDual_gaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) (L : (ι → ℝ) →L[ℝ] ℝ) :
    charFunDual (gaussianPi ι v) L =
      Complex.exp (-(v : ℂ) * (∑ i, (L (Pi.single i 1) : ℂ) ^ 2) / 2) := by
  rw [charFunDual_pi]
  simp_rw [charFunDual_gaussianReal_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]

private def rotate {ι : Type*} (r : ℝ) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ]
    ((ι → ℝ) × (ι → ℝ)) :=
  let fst := ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)
  let snd := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
  (r • (fst + snd)).prod (r • (fst - snd))

private lemma rotate_apply {ι : Type*} {r : ℝ} (w : (ι → ℝ) × (ι → ℝ)) :
    rotate r w = (r • (w.1 + w.2), r • (w.1 - w.2)) := rfl

private lemma rotate_rotate {ι : Type*} {r : ℝ} (hr : r ^ 2 * 2 = 1)
    (w : (ι → ℝ) × (ι → ℝ)) : rotate r (rotate r w) = w := by
  apply Prod.ext
  · funext i
    simp only [rotate_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination w.1 i * hr
  · funext i
    simp only [rotate_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination w.2 i * hr

private lemma rotate_preserves {ι : Type*} [Fintype ι] (v : ℝ≥0) {r : ℝ}
    (hr : r ^ 2 * 2 = 1) :
    MeasurePreserving (rotate (ι := ι) r) ((gaussianPi ι v).prod (gaussianPi ι v))
      ((gaussianPi ι v).prod (gaussianPi ι v)) := by
  classical
  refine ⟨(rotate r).continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  simp only [charFunDual_map, charFunDual_prod, charFunDual_gaussianPi,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    rotate_apply, add_zero, zero_add, sub_zero, zero_sub, smul_neg, ← Complex.exp_add]
  congr 1
  have hr' : (r : ℂ) ^ 2 * 2 = 1 := by exact_mod_cast hr
  have he (x y : ℂ) : ((r : ℂ) * x + r * y) ^ 2 + (r * x - r * y) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hr'
  simp_rw [← add_div, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hadd (x y : ι → ℝ) : L (x, y) = L (x, 0) + L (0, y) := by
    rw [← map_add]
    simp
  have hsm (x y : ι → ℝ) : L (r • x, r • y) = r * (L (x, 0) + L (0, y)) := by
    calc
      _ = r * L (x, y) := L.map_smul r (x, y)
      _ = _ := by rw [hadd x y]
  have hsub (x : ι → ℝ) : L (r • x, -(r • x)) = r * (L (x, 0) - L (0, x)) := by
    rw [← smul_neg, hsm x (-x)]
    have h : L (0, -x) = -L (0, x) := by simpa using L.map_neg (0, x)
    rw [h, sub_eq_add_neg]
  rw [hsm, hsub]
  push_cast
  simp only [mul_add, mul_sub]
  exact he _ _

private def binarySpin {N : ℕ} (u : Fin N → Bool) : Spin N := fun i ↦ if u i then 1 else -1

private lemma binarySpin_mem {N : ℕ} (u : Fin N → Bool) : binarySpin u ∈ binaryCube N := by
  intro i
  unfold binarySpin
  split <;> simp

private lemma binarySpin_range (N : ℕ) : Set.range (@binarySpin N) = binaryCube N := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact binarySpin_mem u
  · intro hx
    classical
    refine ⟨fun i ↦ decide (x i = 1), ?_⟩
    funext i
    rcases hx i with h | h <;> norm_num [binarySpin, h]

private lemma binarySpin_cube {N : ℕ} (u : Fin N → Bool) : binarySpin u ∈ cube N := by
  intro i
  unfold binarySpin
  split <;> norm_num

private lemma dot_binarySpin {N : ℕ} (u : Fin N → Bool) :
    dot (binarySpin u) (binarySpin u) = N := by
  unfold dot
  calc
    _ = ∑ _ : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
      unfold binarySpin
      split <;> norm_num
    _ = _ := by simp

private def coeff {N p : ℕ} (u : Fin N → Bool) (i : Fin p → Fin N) : ℝ :=
  ∏ j : Fin p, binarySpin u (i j)

private lemma coeff_sq {N p : ℕ} (u : Fin N → Bool) (i : Fin p → Fin N) :
    coeff u i ^ 2 = 1 := by
  rw [coeff, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  unfold binarySpin
  split <;> norm_num

private def score {N p : ℕ} (q : ℝ) (u : Fin N → Bool) : Tensor N p →L[ℝ] ℝ :=
  ∑ i : Fin p → Fin N, (-coeff u i / q) • ContinuousLinearMap.proj i

private lemma score_apply {N p : ℕ} (q : ℝ) (u : Fin N → Bool) (A : Tensor N p) :
    score (p := p) q u A = -energy A (binarySpin u) / q := by
  simp only [score, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, energy,
    coeff, ← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma score_single {N p : ℕ} (q : ℝ) (u : Fin N → Bool) (i : Fin p → Fin N) :
    score (p := p) q u (Pi.single i 1) = -coeff u i / q := by
  simp only [score, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private lemma score_law {N p : ℕ} {v : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hvq : q ^ 2 = (Fintype.card (Fin p → Fin N) : ℝ) * (v : ℝ)) (u : Fin N → Bool) :
    (gaussianPi (Fin p → Fin N) v).map (score (p := p) q u) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_eq_charFunDual_smul, charFunDual_gaussianPi, charFun_gaussianReal]
  simp only [smul_apply, smul_eq_mul, score_single, Complex.ofReal_mul,
    mul_pow, Complex.ofReal_div, Complex.ofReal_neg, neg_sq, div_pow]
  have hc : ∀ i : Fin p → Fin N, (coeff u i : ℂ) ^ 2 = 1 := by
    intro i
    exact_mod_cast coeff_sq u i
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_zero,
    NNReal.coe_one, Complex.ofReal_one, one_mul]
  congr 1
  have hvq' : (q : ℂ) ^ 2 = (Fintype.card (Fin p → Fin N) : ℂ) * (v : ℂ) := by
    exact_mod_cast hvq
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hq']
  rw [hvq']
  ring

private def best {N p : ℕ} (q : ℝ) (A : Tensor N p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : Fin N → Bool ↦ score q u A

private lemma score_le_best {N p : ℕ} (q : ℝ) (A : Tensor N p) (u : Fin N → Bool) :
    score q u A ≤ best q A :=
  Finset.le_sup' (fun u ↦ score q u A) (Finset.mem_univ u)

private lemma best_attained {N p : ℕ} (q : ℝ) (A : Tensor N p) :
    ∃ u : Fin N → Bool, best q A = score q u A := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : Fin N → Bool ↦ score q u A)
  exact ⟨u, hu⟩

private lemma measurable_best {N p : ℕ} (q : ℝ) :
    Measurable (best (N := N) (p := p) q) := by
  have h : best (N := N) (p := p) q = Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin N → Bool ↦ (score q u : Tensor N p → ℝ)) := by
    funext A
    rw [Finset.sup'_apply, best]
  rw [h]
  exact Finset.measurable_sup' _ fun u _ ↦ (score q u).continuous.measurable

private lemma minimumEnergy_eq_best {N p : ℕ} (q : ℝ) (hq : 0 < q) (A : Tensor N p) :
    minimumEnergy A (binaryCube N) = (-q / N) * best q A := by
  obtain ⟨u, hu⟩ := best_attained q A
  have hmem : energy A (binarySpin u) ∈ energy A '' binaryCube N :=
    ⟨_, binarySpin_mem u, rfl⟩
  have hleast : ∀ b ∈ energy A '' binaryCube N, energy A (binarySpin u) ≤ b := by
    rintro b ⟨x, hx, rfl⟩
    rw [← binarySpin_range] at hx
    obtain ⟨z, rfl⟩ := hx
    have h := score_le_best q A z
    rw [hu, score_apply, score_apply] at h
    linarith [(div_le_div_iff_of_pos_right hq).1 h]
  have hinf : sInf (energy A '' binaryCube N) = energy A (binarySpin u) :=
    le_antisymm (csInf_le ⟨_, hleast⟩ hmem) (le_csInf ⟨_, hmem⟩ hleast)
  rw [minimumEnergy, hinf, hu, score_apply]
  field_simp [hq.ne']

private def squareBound {ι : Type*} [Fintype ι] (v : ℝ≥0) (A : ι → ℝ) : ℝ :=
  (∑ i, A i ^ 2) / (v : ℝ)

private lemma squareBound_nonneg {ι : Type*} [Fintype ι] (v : ℝ≥0) (A : ι → ℝ) :
    0 ≤ squareBound v A := by
  unfold squareBound
  positivity

private lemma score_sq_le {N p : ℕ} {v : ℝ≥0} {q : ℝ} (hq : 0 < q) (hv : 0 < v)
    (hvq : q ^ 2 = (Fintype.card (Fin p → Fin N) : ℝ) * (v : ℝ))
    (u : Fin N → Bool) (A : Tensor N p) : (score q u A) ^ 2 ≤ squareBound v A := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (coeff (p := p) u)
  simp only [coeff_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [score_apply, div_pow, neg_sq, squareBound]
  apply (div_le_iff₀ (sq_pos_of_pos hq)).2
  change (∑ i, A i * coeff u i) ^ 2 ≤ _
  refine h.trans_eq ?_
  rw [hvq]
  field_simp

private lemma integrable_gaussian_sq (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

private lemma integrable_gaussian_coord_sq {ι : Type*} [Fintype ι] (v : ℝ≥0) (i : ι) :
    Integrable (fun A : ι → ℝ ↦ A i ^ 2) (gaussianPi ι v) :=
  integrable_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 v) (i := i)
    (f := fun x : ℝ ↦ x ^ 2) (integrable_gaussian_sq v)

private lemma integrable_squareBound {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    Integrable (squareBound (ι := ι) v) (gaussianPi ι v) := by
  exact (integrable_finsetSum _ (fun i _ ↦ integrable_gaussian_coord_sq v i)).div_const _

private lemma integral_squareBound {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : 0 < v) :
    ∫ A, squareBound v A ∂gaussianPi ι v = Fintype.card ι := by
  have hz : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ ↦ x)
      (gaussianReal 0 v)), integral_id_gaussianReal] using variance_fun_id_gaussianReal (μ := 0) (v := v)
  simp only [squareBound, integral_div]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_gaussian_coord_sq v i)]
  have hcoord (i : ι) : ∫ A : ι → ℝ, A i ^ 2 ∂gaussianPi ι v = (v : ℝ) :=
    (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 v) (i := i)
      (f := fun x : ℝ ↦ x ^ 2) (integrable_gaussian_sq v).aestronglyMeasurable).trans hz
  simp_rw [hcoord]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp [hv']

private lemma integrable_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (hle : ∀ x, f x ^ 2 ≤ g x) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hg).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  change |f x| ≤ 1 + g x
  nlinarith [hle x, sq_abs (f x), sq_nonneg (|f x| - 1 / 2)]

private lemma gaussian_Icc_pos {a b : ℝ} (hab : a < b) : 0 < gaussianReal 0 1 (Set.Icc a b) := by
  by_contra! h
  have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (s := Set.Icc a b) (le_antisymm h bot_le)
  simp [Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le.mpr hab] at hv

private lemma tail_lower_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Y Q : α → ℝ} (hY : Measurable Y) (hYi : Integrable Y μ)
    (hQi : Integrable Q μ) (hY0 : ∀ x, 0 ≤ Y x) (hQ : ∀ x, Y x ^ 2 ≤ Q x)
    {a₀ d : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ ∫ x, Y x ∂μ) (hd : 0 < d)
    (hQi' : ∫ x, Q x ∂μ = d) :
    a₀ ^ 2 / (256 * d) ≤ μ.real {x | (7 / 8) * (∫ x, Y x ∂μ) ≤ Y x} := by
  let a := ∫ x, Y x ∂μ
  let s := {x | (7 / 8) * a ≤ Y x}
  let R := 16 * d / a₀
  have hR : 0 < R := by dsimp [R]; positivity
  have ha' : 0 < a := ha₀.trans_le ha
  have hs : MeasurableSet s := measurableSet_le measurable_const hY
  have hI : Integrable (s.indicator (fun _ ↦ R)) μ := (integrable_const R).indicator hs
  have hJ : Integrable (fun x ↦ Q x / R) μ := hQi.div_const _
  have hpoint (x : α) : Y x ≤ (7 / 8) * a + s.indicator (fun _ ↦ R) x + Q x / R := by
    have hQ0 : 0 ≤ Q x := (sq_nonneg _).trans (hQ x)
    have hQR := div_nonneg hQ0 hR.le
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      by_cases h : Y x ≤ R
      · linarith
      · have hb : Y x ≤ Q x / R := (le_div_iff₀ hR).2
          (le_trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) (hY0 x)) (by simpa [pow_two] using hQ x))
        linarith
    · rw [Set.indicator_of_notMem hx]
      have h : Y x < (7 / 8) * a := lt_of_not_ge hx
      linarith
  have hC : Integrable (fun _ : α ↦ (7 / 8) * a) μ := integrable_const _
  have h := integral_mono hYi ((hC.add hI).add hJ) hpoint
  rw [integral_add' (hC.add hI) hJ, integral_add' hC hI, integral_div,
    integral_indicator_const _ hs, integral_const, probReal_univ, smul_eq_mul, one_mul,
    smul_eq_mul, hQi'] at h
  change a ≤ (7 / 8) * a + μ.real s * R + d / R at h
  have hdiv : d / R = a₀ / 16 := by dsimp [R]; field_simp
  rw [hdiv] at h
  have hlower : a₀ / 16 / R ≤ μ.real s := (div_le_iff₀ hR).2 (by linarith)
  have heq : a₀ / 16 / R = a₀ ^ 2 / (256 * d) := by
    dsimp [R]
    field_simp
    ring
  rwa [heq] at hlower

private lemma measure_witness {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite κ] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (s : Set α) (hs : MeasurableSet s) (L : κ → Set α) (R : κ → Set β)
    (hL : ∀ i, MeasurableSet (L i)) (hR : ∀ i, MeasurableSet (R i))
    (b : ℝ≥0∞) (hb : ∀ i, ν (R i) = b) (hw : ∀ x ∈ s, ∃ i, x ∈ L i) :
    b * μ s ≤ (μ.prod ν) (⋃ i, L i ×ˢ R i) := by
  have hE : MeasurableSet (⋃ i, L i ×ˢ R i) := MeasurableSet.iUnion fun i ↦ (hL i).prod (hR i)
  rw [← lintegral_indicator_const hs b, Measure.prod_apply hE]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i, hi⟩ := hw x hx
    rw [← hb i]
    exact measure_mono fun y hy ↦ Set.mem_iUnion.2 ⟨i, hi, hy⟩
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

private lemma decorrelation_bound (p : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N →
    ((tensorLaw N p).prod (tensorLaw N p)).real (decorrelationEvent N p (1 / 2)) ≤
      1 - K / (N : ℝ) ^ p := by
  let a₀ := (gaussianReal 0 1).real (Set.Icc 1 2)
  have ha₀ : 0 < a₀ := ENNReal.toReal_pos (gaussian_Icc_pos (by norm_num)).ne'
    (measure_ne_top _ _)
  let J := Set.Icc (-(a₀ / 8)) (a₀ / 8)
  let b := gaussianReal 0 1 J
  have hb : 0 < b.toReal := ENNReal.toReal_pos (gaussian_Icc_pos (by linarith)).ne'
    (measure_ne_top _ _)
  refine ⟨b.toReal * (a₀ ^ 2 / 256), by positivity, ?_⟩
  intro N hN
  let I := Fin p → Fin N
  let v : ℝ≥0 := ((N : ℝ≥0) ^ (p - 1))⁻¹
  let μ := gaussianPi I v
  let d : ℝ := Fintype.card I
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : 0 < v := inv_pos.mpr (pow_pos (by exact_mod_cast hN) _)
  have hd' : d = (N : ℝ) ^ p := by simp [d, I]
  have hd : 0 < d := hd'.symm ▸ pow_pos hN' _
  let q := Real.sqrt (d * v)
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hd hv')
  have hvq : q ^ 2 = d * v := Real.sq_sqrt (mul_nonneg hd.le hv'.le)
  have hm (u : Fin N → Bool) : Measurable (score (p := p) q u) :=
    (score q u).continuous.measurable
  have hmap (u : Fin N → Bool) (B : Set ℝ) (hB : MeasurableSet B) :
      μ (score (p := p) q u ⁻¹' B) = gaussianReal 0 1 B := by
    rw [← Measure.map_apply (hm u) hB, score_law hq hvq]
  have hbestSquare (A : Tensor N p) : best q A ^ 2 ≤ squareBound v A := by
    obtain ⟨u, hu⟩ := best_attained q A
    rw [hu]
    exact score_sq_le hq hv hvq u A
  let Y (A : Tensor N p) := max 0 (best q A)
  have hY : Measurable Y := measurable_const.max (measurable_best q)
  have hY0 (A : Tensor N p) : 0 ≤ Y A := le_max_left _ _
  have hYSquare (A : Tensor N p) : Y A ^ 2 ≤ squareBound v A := by
    rcases le_total (best q A) 0 with h | h
    · simpa [Y, max_eq_left h] using squareBound_nonneg v A
    · simpa [Y, max_eq_right h] using hbestSquare A
  have hbI : Integrable (best (N := N) (p := p) q) μ :=
    integrable_of_sq_le (measurable_best q) (integrable_squareBound v) hbestSquare
  have hYI : Integrable Y μ := integrable_of_sq_le hY (integrable_squareBound v) hYSquare
  let a := ∫ A, Y A ∂μ
  have hbestMean : (∫ A, best q A ∂μ) ≤ a :=
    integral_mono hbI hYI (fun _ ↦ le_max_right _ _)
  have hmean : meanGroundEnergy N p = (-q / N) * (∫ A, best q A ∂μ) := by
    simp only [meanGroundEnergy, minimumEnergy_eq_best q hq, integral_const_mul]
    rfl
  have ha : a₀ ≤ a := by
    let u : Fin N → Bool := fun _ ↦ false
    let B := score (p := p) q u ⁻¹' Set.Icc (1 : ℝ) 2
    have hB : MeasurableSet B := (hm u) measurableSet_Icc
    calc
      a₀ = ∫ A, B.indicator (fun _ ↦ (1 : ℝ)) A ∂μ := by
        change a₀ = ∫ A, B.indicator (1 : Tensor N p → ℝ) A ∂μ
        rw [integral_indicator_one hB, measureReal_def, hmap u _ measurableSet_Icc]
        rfl
      _ ≤ a := integral_mono ((integrable_const _).indicator hB) hYI (fun A ↦ by
        by_cases hA : A ∈ B
        · rw [Set.indicator_of_mem hA]
          exact hA.1.trans ((score_le_best q A u).trans (le_max_right _ _))
        · rw [Set.indicator_of_notMem hA]
          exact hY0 A)
  have ha' : 0 < a := ha₀.trans_le ha
  let s := {A : Tensor N p | (7 / 8) * a ≤ Y A}
  have hs : MeasurableSet s := measurableSet_le measurable_const hY
  have htail : a₀ ^ 2 / (256 * d) ≤ μ.real s :=
    tail_lower_bound hY hYI (integrable_squareBound v) hY0 hYSquare ha₀ ha hd (integral_squareBound hv)
  let L (u : Fin N → Bool) := score (p := p) q u ⁻¹' Set.Ici ((7 / 8) * a)
  let R (u : Fin N → Bool) := score (p := p) q u ⁻¹' J
  have hL (u : Fin N → Bool) : MeasurableSet (L u) := (hm u) measurableSet_Ici
  have hR (u : Fin N → Bool) : MeasurableSet (R u) := (hm u) measurableSet_Icc
  have hw (A : Tensor N p) (hA : A ∈ s) : ∃ u, A ∈ L u := by
    obtain ⟨u, hu⟩ := best_attained q A
    refine ⟨u, ?_⟩
    change (7 / 8) * a ≤ max 0 (best q A) at hA
    rw [hu] at hA
    rcases le_max_iff.mp hA with h | h
    · linarith
    · exact h
  let E := ⋃ u, L u ×ˢ R u
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun u ↦ (hL u).prod (hR u))
  have hprobE : b.toReal * (a₀ ^ 2 / (256 * d)) ≤ (μ.prod μ).real E := by
    have h := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) E)
      (measure_witness s hs L R hL hR b (fun u ↦ hmap u J measurableSet_Icc) hw)
    rw [ENNReal.toReal_mul] at h
    exact (mul_le_mul_of_nonneg_left htail ENNReal.toReal_nonneg).trans h
  let r := Real.sqrt (1 / 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr : r ^ 2 * 2 = 1 := by linarith
  have hrle : (2 / 3 : ℝ) ≤ r := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2 / 3 + r by positivity)]
  have hrot := rotate_preserves (ι := I) v hr
  have hsubset : decorrelationEvent N p (1 / 2) ⊆ ((rotate r) ⁻¹' E)ᶜ := by
    intro w hgood
    change rotate r w ∉ E
    intro hbad
    let z := rotate r w
    obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hbad
    have hsum : (7 / 8) * a ≤ score q u z.1 := hu.1
    have hdiff : score q u z.2 ∈ J := hu.2
    have hinv : rotate r z = w := rotate_rotate hr w
    have hscaled {x : ℝ} (hx : (3 / 4) * a ≤ x) : a / 2 ≤ r * x := by
      calc
        a / 2 = (2 / 3) * ((3 / 4) * a) := by ring
        _ ≤ r * x := mul_le_mul hrle hx (by positivity) hr0
    have h₁ : a / 2 ≤ score q u w.1 := by
      rw [← hinv]
      simp only [rotate_apply, map_smul, map_add, smul_eq_mul]
      exact hscaled (by linarith [hdiff.1])
    have h₂ : a / 2 ≤ score q u w.2 := by
      rw [← hinv]
      simp only [rotate_apply, map_smul, map_sub, smul_eq_mul]
      exact hscaled (by linarith [hdiff.2])
    have henergy (T : Tensor N p) (hT : a / 2 ≤ score q u T) :
        energy T (binarySpin u) / N ≤ (1 - 1 / 2) * meanGroundEnergy N p := by
      have he : energy T (binarySpin u) / N = (-q / N) * score q u T := by
        rw [score_apply]
        field_simp [hq.ne']
      rw [he, hmean]
      have h := (div_le_div_of_nonneg_right hbestMean (by norm_num : (0 : ℝ) ≤ 2)).trans hT
      calc
        _ ≤ (-q / N) * ((∫ A, best q A ∂μ) / 2) :=
          mul_le_mul_of_nonpos_left h (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hN'.le)
        _ = _ := by ring
    have hdot := hgood (binarySpin u) (binarySpin_cube u) (binarySpin u) (binarySpin_cube u)
      (henergy w.1 h₁) (henergy w.2 h₂)
    rw [dot_binarySpin, abs_of_nonneg hN'.le] at hdot
    linarith
  change (μ.prod μ).real (decorrelationEvent N p (1 / 2)) ≤ _
  calc
    _ ≤ (μ.prod μ).real (((rotate r) ⁻¹' E)ᶜ) := measureReal_mono hsubset
    _ = 1 - (μ.prod μ).real E := by
      rw [probReal_compl_eq_one_sub (hrot.measurable hE), hrot.measureReal_preimage hE.nullMeasurableSet]
    _ ≤ 1 - b.toReal * (a₀ ^ 2 / 256) / (N : ℝ) ^ p := by
      rw [← hd', mul_div_assoc, div_div]
      exact sub_le_sub_left hprobE 1

end

end OMA.S_arxiv_1911_06943

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_06943.main) := by
  intro h
  obtain ⟨c, hc, hlikely⟩ := (h 4 (by decide) (by decide)).2 (1 / 2) (by norm_num)
  obtain ⟨K, hK, hbound⟩ := decorrelation_bound 4
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (c * N) ^ 4 * Real.exp (-(c * N)) < c ^ 4 * K :=
    hlim.eventually (gt_mem_nhds (mul_pos (pow_pos hc _) hK))
  obtain ⟨N, hN, hp, hn⟩ := (hsmall.and (hlikely.and (eventually_gt_atTop 0))).exists
  have hn' : 0 < (N : ℝ) ^ 4 := pow_pos (by exact_mod_cast hn) _
  have hlow : K / (N : ℝ) ^ 4 ≤ Real.exp (-c * N) := by
    change 1 - Real.exp (-c * N) ≤
      ((tensorLaw N 4).prod (tensorLaw N 4)).real (decorrelationEvent N 4 (1 / 2)) at hp
    linarith [hbound N hn]
  have hcontr : c ^ 4 * K ≤ (c * N) ^ 4 * Real.exp (-(c * N)) := by
    calc
      _ ≤ c ^ 4 * (Real.exp (-c * N) * (N : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hn').1 hlow) (pow_nonneg hc.le _)
      _ = _ := by rw [mul_pow, neg_mul]; ring
  exact (not_lt_of_ge hcontr) hN
