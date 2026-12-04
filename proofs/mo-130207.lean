import OMAStatements.S_mo_130207
open OMA.S_mo_130207
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private lemma mo_gauss :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      c * Real.exp (-C * Real.sqrt t) ≤
        ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, 5, hc, by norm_num, ?_⟩
  intro t ht
  let a := Real.sqrt (Real.sqrt t)
  have ht0 : 0 ≤ t := by linarith
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ha4 : a ^ 4 = t := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ha2, Real.sq_sqrt ht0]
  have ha : 1 ≤ a := by
    have hh := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_one] at hh
    simpa [a] using Real.sqrt_le_sqrt hh
  let s := Set.Ioc (2 * a) (2 * a + 1)
  have hs : s ⊆ {x : ℝ | t < x ^ 4 - 3} := by
    intro x hx
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * a) hx.1.le (4 : ℕ)
    change t < x ^ 4 - 3
    rw [mul_pow, ha4] at h
    linarith
  refine le_trans ?_ (measureReal_mono hs)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => (gaussianPDFReal_pos _ _ _ (by norm_num)).le))]
  have hl (x : ℝ) (hx : x ∈ s) : c * Real.exp (-5 * Real.sqrt t) ≤ gaussianPDFReal 0 1 x := by
    have hx0 : 0 ≤ x := by dsimp [s] at hx; linarith [hx.1]
    have hx3 : x ≤ 3 * a := by dsimp [s] at hx; linarith [hx.2]
    have hh := pow_le_pow_left₀ hx0 hx3 (2 : ℕ)
    rw [mul_pow, ha2] at hh
    simp [gaussianPDFReal, c]
    gcongr
    nlinarith [Real.sqrt_nonneg t]
  have hi : IntegrableOn (fun _ : ℝ => c * Real.exp (-5 * Real.sqrt t)) s :=
    integrableOn_const (by simp [s, Real.volume_Ioc])
  have hh := setIntegral_mono_on hi (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hl
  simpa [s, Measure.real, Real.volume_Ioc] using hh

private lemma mo_expMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → ℝ} (hm : Measurable W)
    (ht : ∀ u : ℝ, 0 < u → (μ {x | u < W x}).toReal ≤ Real.exp (1-u)) :
    Integrable (fun x => Real.exp (W x / 2)) μ ∧
      (∫ x, Real.exp (W x / 2) ∂μ) ≤ 1 + Real.exp 1 := by
  let F : Ω → ℝ := fun x => Real.exp (W x / 2)
  have hF : Measurable F := (hm.div_const 2).exp
  have hn : ∀ x, 0 ≤ F x := fun x => (Real.exp_pos _).le
  have hb (v : ℝ) (hv : 1 < v) :
      μ {x | v < F x} ≤ ENNReal.ofReal (Real.exp 1 * v ^ (-2 : ℝ)) := by
    have hv0 : 0 < v := by linarith
    have hlog := Real.log_pos hv
    have he : {x | v < F x} = {x | 2 * Real.log v < W x} := by
      ext x
      simp only [Set.mem_ofPred_eq, F, ← Real.log_lt_iff_lt_exp hv0]
      constructor <;> intro hh <;> linarith
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (1 - 2 * Real.log v) := ht _ (by positivity)
      _ = _ := by rw [Real.rpow_def_of_pos hv0, ← Real.exp_add]; congr 1; ring
  have hi : IntegrableOn (fun v : ℝ => Real.exp 1 * v ^ (-2 : ℝ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hfinite : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (1 + Real.exp 1) := by
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hn) hF.aemeasurable,
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      Measure.restrict_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, lintegral_add_measure,
      ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le]
    apply add_le_add
    · calc
        _ ≤ ∫⁻ _ : ℝ in Set.Ioc 0 1, (1 : ℝ≥0∞) := lintegral_mono fun v => by
          simpa using (measure_mono (μ := μ) (Set.subset_univ {x | v < F x}))
        _ = ENNReal.ofReal 1 := by simp [Measure.restrict_apply, Real.volume_Ioc]
    · have hInt : (∫ v : ℝ in Set.Ioi 1, Real.exp 1 * v ^ (-2 : ℝ)) = Real.exp 1 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
          (by norm_num : (0 : ℝ) < 1)]
        norm_num
      rw [← hInt, integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (show 0 ≤ v by linarith [hv.out]) _))) hi.aestronglyMeasurable,
        ENNReal.ofReal_toReal hi.lintegral_lt_top.ne]
      exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hb))
  refine ⟨⟨hF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simpa only [F, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hfinite.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hF.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 1 + Real.exp 1 by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinite

private lemma mo_rpow_exp (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ s ≤ (4*s) ^ s * Real.exp (x/4) := by
  have hb : 0 < 4*s := by positivity
  have h : x / (4*s) ≤ Real.exp (x / (4*s)) := by
    linarith [Real.add_one_le_exp (x / (4*s))]
  have hh := Real.rpow_le_rpow (div_nonneg hx hb.le) h hs.le
  rw [Real.div_rpow hx hb.le, Real.rpow_def_of_pos (Real.exp_pos _) s, Real.log_exp] at hh
  have he : x / (4*s) * s = x/4 := by field_simp
  rw [he] at hh
  simpa [mul_comm] using (div_le_iff₀ (Real.rpow_pos_of_pos hb s)).mp hh

private lemma mo_weight (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ),
      Measurable V → (∀ x, 0 ≤ V x) →
      (∀ u : ℝ, 0 < u → (μ {x | u < V x ^ a}).toReal ≤ Real.exp (1-u)) →
      Integrable V μ ∧
        let Y := fun x => V x - ∫ w, V w ∂μ
        Integrable (fun x => (Y x)^2 * Real.exp ((1/4) * |Y x| ^ a)) μ ∧
          (∫ x, (Y x)^2 * Real.exp ((1/4) * |Y x| ^ a) ∂μ) ≤ M := by
  let B := 1 + Real.exp 1
  let A := (4*(1/a)) ^ (1/a) * B
  let D := (4*(2/a)) ^ (2/a) + A^2
  let G := D * Real.exp ((1/4) * A ^ a)
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨max 1 (G*B), le_max_left _ _, ?_⟩
  intro Ω _ μ _ V hV hV0 ht
  let W := fun x => V x ^ a
  obtain ⟨hi, hI⟩ := mo_expMoment μ (show Measurable W by fun_prop) ht
  have hraw (s : ℝ) (hs : 0 < s) (x : Ω) :
      V x ^ s ≤ (4*(s/a)) ^ (s/a) * Real.exp (W x / 4) := by
    have hh := mo_rpow_exp (s/a) (W x) (by positivity) (Real.rpow_nonneg (hV0 x) _)
    have he : a * (s/a) = s := by field_simp
    simpa only [W, ← Real.rpow_mul (hV0 x), he] using hh
  have hvbd (x : Ω) : V x ≤ (4*(1/a)) ^ (1/a) * Real.exp (W x / 2) := by
    refine (show V x ≤ (4*(1/a)) ^ (1/a) * Real.exp (W x / 4) by simpa using hraw 1 one_pos x).trans ?_
    gcongr
    have hw : 0 ≤ W x := Real.rpow_nonneg (hV0 x) _
    linarith
    norm_num
  have hiv : Integrable V μ := (hi.const_mul _).mono' hV.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hV0 x)] using hvbd x)
  refine ⟨hiv, ?_⟩
  dsimp only
  let m := ∫ w, V w ∂μ
  have hm0 : 0 ≤ m := integral_nonneg hV0
  have hmA : m ≤ A := calc
    m ≤ ∫ x, (4*(1/a)) ^ (1/a) * Real.exp (W x / 2) ∂μ :=
      integral_mono hiv (hi.const_mul _) hvbd
    _ ≤ A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hI (by positivity)
  have hdom (x : Ω) :
      (V x-m)^2 * Real.exp ((1/4) * |V x-m| ^ a) ≤ G * Real.exp (W x / 2) := by
    have hmax : |V x-m| ≤ max (V x) A := by
      rw [abs_le]
      constructor <;> linarith [le_max_left (V x) A, le_max_right (V x) A, hV0 x]
    have hpow : |V x-m| ^ a ≤ W x + A ^ a := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hmax ha.le).trans ?_
      rcases le_total (V x) A with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (hV0 x) _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hA _)
    have hsq : (V x-m)^2 ≤ D * Real.exp (W x / 4) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hmax 2).trans ?_
      have hw : 0 ≤ W x := Real.rpow_nonneg (hV0 x) _
      have hE : 1 ≤ Real.exp (W x / 4) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
      rcases le_total (V x) A with h | h
      · rw [max_eq_right h]
        calc
          A^2 ≤ D * 1 := by rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hE hD
      · rw [max_eq_left h]
        refine (show (V x)^2 ≤ (4*(2/a)) ^ (2/a) * Real.exp (W x / 4) by
          simpa only [Real.rpow_two] using hraw 2 (by norm_num) x).trans ?_
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        dsimp [D]
        exact le_add_of_nonneg_right (sq_nonneg _)
    calc
      _ ≤ (D * Real.exp (W x / 4)) * Real.exp ((1/4) * (W x + A ^ a)) :=
        mul_le_mul hsq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp [G]; rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmY : Measurable (fun x => (V x-m)^2 * Real.exp ((1/4) * |V x-m| ^ a)) := by fun_prop
  have hiY : Integrable (fun x => (V x-m)^2 * Real.exp ((1/4) * |V x-m| ^ a)) μ :=
    (hi.const_mul G).mono' hmY.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom x)
  refine ⟨hiY, (integral_mono hiY (hi.const_mul G) hdom).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hI hG).trans (le_max_right _ _)

private lemma mo_exp_upper (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp (max x 0) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  have h₁ : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Real.exp_zero, mul_one]
    have h₂ := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h
    nlinarith
  · rw [max_eq_left h]
    have h₂ := mul_le_mul_of_nonneg_left h₁ h
    nlinarith

private lemma mo_interp {a t z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (ht : 0 < t) (hz : 0 ≤ z) (hzt : z ≤ t) :
    (t ^ a / t) * z ≤ z ^ a := by
  obtain rfl | hz := hz.eq_or_lt
  · simp [Real.zero_rpow ha.ne']
  have hh := Real.rpow_le_rpow hz.le hzt (sub_nonneg.mpr ha1)
  have he (v : ℝ) (hv : 0 < v) : v ^ a * v ^ (1-a) = v := by
    rw [← Real.rpow_add hv, show a + (1-a) = 1 by ring, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  calc
    t^a * z = (t^a * z^a) * z^(1-a) := by rw [mul_assoc, he z hz]
    _ ≤ (t^a * z^a) * t^(1-a) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = z^a * t := by rw [mul_comm (t^a) (z^a), mul_assoc, he t ht]

private lemma mo_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hi : Integrable F μ) (hF : ∀ x, 0 ≤ F x)
    {A : Set Ω} {u b : ℝ} (hu : 0 < u) (hA : ∀ x ∈ A, u ≤ F x)
    (hb : (∫ x, F x ∂μ) ≤ b) : μ.real A ≤ b/u := by
  apply (le_div_iff₀ hu).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hA) hu.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF) hi u).trans hb)

private lemma mo_oneSide {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hi : ∀ i, Integrable (Y i) μ) (hc : ∀ i, (∫ x, Y i x ∂μ) = 0)
    {a b M t l : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (ht : 0 < t)
    (hl : 0 ≤ l) (hlt : l ≤ b * (t ^ a / t))
    (hH : ∀ i, Integrable (fun x => (Y i x)^2 * Real.exp (b * |Y i x| ^ a)) μ)
    (hM : ∀ i, (∫ x, (Y i x)^2 * Real.exp (b * |Y i x| ^ a) ∂μ) ≤ M) :
    μ.real {x | t < ∑ i, min (Y i x) t} ≤ Real.exp ((n : ℝ)*l^2*M-l*t) := by
  let Z : Fin n → Ω → ℝ := fun i x => min (Y i x) t
  let F : Fin n → Ω → ℝ := fun i x => Real.exp (l * Z i x)
  have hZ (i : Fin n) : Measurable (Z i) := (hm i).min measurable_const
  have hF (i : Fin n) : Measurable (F i) := (measurable_const.mul (hZ i)).exp
  have hZint (i : Fin n) : Integrable (Z i) μ := (hi i).abs.mono' (hZ i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change ‖min (Y i x) t‖ ≤ |Y i x|
      rw [Real.norm_eq_abs]
      rcases le_total (Y i x) t with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_pos ht, abs_of_nonneg (ht.le.trans h)]; exact h)
  have hFi (i : Fin n) : Integrable (F i) μ :=
    (integrable_const (Real.exp (l*t))).mono' (hF i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        change ‖Real.exp (l * min (Y i x) t)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hl))
  have hpoint (i : Fin n) (x : Ω) :
      F i x ≤ 1 + l * Z i x + l^2 * ((Y i x)^2 * Real.exp (b * |Y i x|^a)) := by
    refine (mo_exp_upper (l * Z i x)).trans ?_
    have hmax : max (Z i x) 0 ≤ |Y i x| :=
      max_le ((min_le_left _ _).trans (le_abs_self _)) (abs_nonneg _)
    have hmax' : max (Z i x) 0 ≤ t := max_le (min_le_right _ _) ht.le
    have hz : 0 ≤ max (Z i x) 0 := le_max_right _ _
    have hex : max (l * Z i x) 0 ≤ b * |Y i x| ^ a := by
      rw [← mul_zero l, ← mul_max_of_nonneg _ _ hl]
      calc
        _ ≤ (b * (t^a/t)) * max (Z i x) 0 := mul_le_mul_of_nonneg_right hlt hz
        _ ≤ b * max (Z i x) 0 ^ a := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mo_interp ha ha1 ht hz hmax') hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hmax ha.le) hb
    have hab : |Z i x| ≤ |Y i x| := by
      change |min (Y i x) t| ≤ _
      rcases le_total (Y i x) t with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_pos ht, abs_of_nonneg (ht.le.trans h)]; exact h
    have hsq : (Z i x)^2 ≤ (Y i x)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [mul_pow, mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hsq (Real.exp_le_exp.mpr hex) (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg l)) _
  have hmean (i : Fin n) : (∫ x, F i x ∂μ) ≤ Real.exp (l^2*M) := by
    have hZi : (∫ x, Z i x ∂μ) ≤ 0 := (integral_mono (hZint i) (hi i) (fun _ => min_le_left _ _)).trans_eq (hc i)
    have hconst : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    have hh := integral_mono (hFi i) ((hconst.add ((hZint i).const_mul l)).add ((hH i).const_mul (l^2))) (hpoint i)
    simp only [Pi.add_apply] at hh
    have hs₁ := integral_add (hconst.add ((hZint i).const_mul l)) ((hH i).const_mul (l^2))
    have hs₂ := integral_add hconst ((hZint i).const_mul l)
    simp only [Pi.add_apply] at hs₁ hs₂
    rw [hs₁, hs₂, integral_const_mul, integral_const_mul] at hh
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hh
    exact hh.trans ((by nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hZi,
      mul_le_mul_of_nonneg_left (hM i) (sq_nonneg l)] : _ ≤ l^2*M+1).trans (Real.add_one_le_exp _))
  have hFn : iIndepFun F μ := hind.comp (fun _ y => Real.exp (l * min y t)) (fun _ => by fun_prop)
  let S : Ω → ℝ := fun x => Real.exp (l * ∑ i, Z i x)
  have hS (x : Ω) : S x = ∏ i, F i x := by simp [S, F, Finset.mul_sum, Real.exp_sum]
  have hSm : Measurable S := by
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => hZ i)).exp
  have hSi : Integrable S μ :=
    (integrable_const (Real.exp (l * ((n : ℝ)*t)))).mono' hSm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        change ‖Real.exp (l * ∑ i, Z i x)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hl
        simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => min_le_right (Y i x) t))
  have hSmean : (∫ x, S x ∂μ) ≤ Real.exp ((n : ℝ)*l^2*M) := by
    simp only [hS]
    have he := hFn.integral_prod_eq_prod_integral (fun i => (hF i).aestronglyMeasurable)
    simp only [Finset.prod_apply] at he
    rw [he]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (l^2*M) :=
        Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le) (fun i _ => hmean i)
      _ = _ := by simp [← Real.exp_nat_mul, mul_assoc]
  have hh := mo_markov hSi (fun _ => (Real.exp_pos _).le) (Real.exp_pos (l*t))
    (A := {x | t < ∑ i, Z i x}) (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hl))
    hSmean
  simpa only [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, sub_eq_add_neg] using hh

private lemma mo_concentration (a M : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hM1 : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (Y : Fin n → Ω → ℝ), 0 < n →
      (∀ i, Measurable (Y i)) → iIndepFun Y μ →
      (∀ i, Integrable (Y i) μ) → (∀ i, (∫ x, Y i x ∂μ) = 0) →
      (∀ i, Integrable (fun x => (Y i x)^2 * Real.exp ((1/4) * |Y i x|^a)) μ) →
      (∀ i, (∫ x, (Y i x)^2 * Real.exp ((1/4) * |Y i x|^a) ∂μ) ≤ M) →
      ∀ t : ℝ, 0 < t →
        μ.real {x | t < |∑ i, Y i x|} ≤ 2 * Real.exp (-c * min (t^2 / (n : ℝ)) (t^a)) := by
  let b : ℝ := 1/4
  let d := min b (1/(2*M))
  have hM0 : 0 < M := by linarith
  have hb : 0 < b := by norm_num [b]
  have hd : 0 < d := lt_min hb (by positivity)
  have hdb : d ≤ b := min_le_left _ _
  have hdM : d*M ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*M by positivity)).mp
      (min_le_right b (1/(2*M)))
    linarith
  let L := 1 + 4*M/d
  let c := min (d/4) (Real.log 2 / L)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n Y hn hm hind hi hcenter hH hM t ht
  let m := min (t^2 / (n : ℝ)) (t^a)
  change μ.real _ ≤ 2 * Real.exp (-c * m)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm0 : 0 < m := lt_min (by positivity) (Real.rpow_pos_of_pos ht _)
  have hmt : m ≤ t^a := min_le_right _ _
  have hmn : m ≤ t^2 / (n : ℝ) := min_le_left _ _
  by_cases hs : m ≤ L
  · refine measureReal_le_one.trans ?_
    have hcl : c ≤ Real.log 2 / L := min_le_right _ _
    have hh : c*m ≤ Real.log 2 := (mul_le_mul_of_nonneg_left hs hc.le).trans ((le_div_iff₀ hL0).mp hcl)
    have he := Real.exp_le_exp.mpr (show -Real.log 2 ≤ -c*m by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    linarith
  have hm1 : 1 ≤ m := hL.trans (le_of_not_ge hs)
  let l := d*m/t
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hlt : l ≤ b * (t^a/t) := by
    dsimp [l]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul hdb hmt hm0.le hb.le) ht.le
  have hltEq : l*t = d*m := by dsimp [l]; field_simp
  have hnmt : (n : ℝ)*m ≤ t^2 := by linarith [(le_div_iff₀ hn0).mp hmn]
  have hnl : (n : ℝ)*l*M ≤ t/2 := calc
    _ = ((n : ℝ)*m)*(d*M)/t := by dsimp [l]; ring
    _ ≤ (t^2*(1/2))/t := div_le_div_of_nonneg_right
      (mul_le_mul hnmt hdM (by positivity) (sq_nonneg t)) ht.le
    _ = _ := by field_simp <;> ring
  have hex : (n : ℝ)*l^2*M-l*t ≤ -d*m/2 := by
    have hh := mul_le_mul_of_nonneg_right hnl hl
    nlinarith only [hh, hltEq]
  let P := {x | t < ∑ i, min (Y i x) t}
  let N := {x | t < ∑ i, min (-Y i x) t}
  let E := ⋃ i, {x | t < |Y i x|}
  have hP : μ.real P ≤ Real.exp (-d*m/2) :=
    (mo_oneSide μ Y hm hind hi hcenter ha ha1 hb.le ht hl hlt hH hM).trans (Real.exp_le_exp.mpr hex)
  have hN : μ.real N ≤ Real.exp (-d*m/2) := by
    let Y' : Fin n → Ω → ℝ := fun i x => -Y i x
    have hind' : iIndepFun Y' μ := hind.comp (fun _ x => -x) (fun _ => measurable_neg)
    have hi' (i : Fin n) : Integrable (Y' i) μ := (hi i).neg
    have hc' (i : Fin n) : (∫ x, Y' i x ∂μ) = 0 := by simp [Y', integral_neg, hcenter i]
    have hH' (i : Fin n) : Integrable (fun x => (Y' i x)^2 * Real.exp (b * |Y' i x|^a)) μ := by
      simpa [Y', b] using hH i
    have hM' (i : Fin n) : (∫ x, (Y' i x)^2 * Real.exp (b * |Y' i x|^a) ∂μ) ≤ M := by
      simpa [Y', b] using hM i
    exact (mo_oneSide μ Y' (fun i => (hm i).neg) hind' hi' hc' ha ha1 hb.le ht hl hlt hH' hM').trans
      (Real.exp_le_exp.mpr hex)
  have htail (i : Fin n) : μ.real {x | t < |Y i x|} ≤ M / (t^2 * Real.exp (b*t^a)) := by
    apply mo_markov (hH i) (fun _ => by positivity) (by positivity) _ (hM i)
    intro x hx
    change t < |Y i x| at hx
    rw [← sq_abs (Y i x)]
    exact mul_le_mul (pow_le_pow_left₀ ht.le hx.le 2)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hx.le ha.le) hb.le))
      (Real.exp_pos _).le (sq_nonneg _)
  have hE : μ.real E ≤ M * Real.exp (-d*m/2) := calc
    _ ≤ ∑ i, μ.real {x | t < |Y i x|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, M / (t^2 * Real.exp (b*t^a)) := Finset.sum_le_sum fun i _ => htail i
    _ = ((n : ℝ)/t^2)*M*Real.exp (-(b*t^a)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_neg]
      ring
    _ ≤ M*Real.exp (-d*m/2) := by
      have hh : (n : ℝ)/t^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos ht)).mpr
        (by simpa using (mul_le_mul_of_nonneg_left hm1 hn0.le).trans hnmt)
      calc
        _ ≤ 1*M*Real.exp (-(b*t^a)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hM0.le) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [one_mul]
          apply mul_le_mul_of_nonneg_left _ hM0.le
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul hdb hmt hm0.le hb.le
          calc
            -(b*t^a) ≤ -(d*m) := neg_le_neg h
            _ ≤ -d*m/2 := by
              rw [neg_mul, neg_div]
              exact neg_le_neg (div_le_self (mul_nonneg hd.le hm0.le) (by norm_num))
  have hsub : {x | t < |∑ i, Y i x|} ⊆ (P ∪ N) ∪ E := by
    intro x hx
    by_cases hxe : x ∈ E
    · exact Or.inr hxe
    have hxy (i : Fin n) : |Y i x| ≤ t := le_of_not_gt
      (fun hi' => hxe (Set.mem_iUnion.mpr ⟨i, hi'⟩))
    have hpos (i : Fin n) : min (Y i x) t = Y i x :=
      min_eq_left ((le_abs_self _).trans (hxy i))
    have hneg (i : Fin n) : min (-Y i x) t = -Y i x :=
      min_eq_left ((neg_le_abs _).trans (hxy i))
    change t < |∑ i, Y i x| at hx
    rcases le_total 0 (∑ i, Y i x) with h | h
    · rw [abs_of_nonneg h] at hx
      exact Or.inl (Or.inl (show t < ∑ i, min (Y i x) t by simpa only [hpos] using hx))
    · rw [abs_of_nonpos h] at hx
      exact Or.inl (Or.inr (show t < ∑ i, min (-Y i x) t by
        simpa only [hneg, Finset.sum_neg_distrib] using hx))
  have hML : M ≤ d*m/4 := by
    have hh : 4*M/d ≤ m := (show 4*M/d ≤ L by dsimp [L]; linarith).trans (le_of_not_ge hs)
    have hh' := (div_le_iff₀ hd).mp hh
    linarith
  calc
    _ ≤ μ.real (P ∪ N) + μ.real E := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ (μ.real P + μ.real N) + μ.real E := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ 2*(1+M)*Real.exp (-d*m/2) := by
      nlinarith only [hP,hN,hE,mul_nonneg hM0.le (Real.exp_pos (-d*m/2)).le]
    _ ≤ 2 * Real.exp (-c*m) := by
      calc
        _ ≤ 2 * Real.exp M * Real.exp (-d*m/2) := by
          have hh := Real.add_one_le_exp M
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (Real.exp_pos _).le
        _ = 2 * Real.exp (M-d*m/2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right (min_le_left (d/4) (Real.log 2/L)) hm0.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          change c*m ≤ d/4*m at hh
          linarith only [hh, hML]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_130207.main := by
  constructor
  · intro q p hq hp
    have hq0 : 0 < q := by rcases hq with rfl | rfl <;> omega
    have hp0 : 0 < p := by omega
    have hqp : q ≤ p := by rcases hq with rfl | rfl <;> omega
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
    let a : ℝ := (q : ℝ)/(p : ℝ)
    have ha : 0 < a := div_pos hqr hpr
    have ha1 : a ≤ 1 := (div_le_one hpr).2 (by exact_mod_cast hqp)
    obtain ⟨M, hM, hWeight⟩ := mo_weight a ha
    obtain ⟨c, hc, hConc⟩ := mo_concentration a M ha ha1 hM
    refine ⟨c, hc, ?_⟩
    intro Ω _ μ _ n X K hn hK hX hind hTail t ht
    let V : Fin n → Ω → ℝ := fun i x => (|X i x|/K)^p
    let Y : Fin n → Ω → ℝ := fun i x => V i x - ∫ w, V i w ∂μ
    have hV (i : Fin n) : Measurable (V i) := ((hX i).abs.div_const K).pow_const p
    have hV0 (i : Fin n) (x : Ω) : 0 ≤ V i x := by dsimp [V]; positivity
    have hVa (i : Fin n) (x : Ω) : V i x ^ a = (|X i x|/K)^q := by
      have hh : (p : ℝ)*a = (q : ℝ) := by dsimp [a]; field_simp
      simp only [V, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ |X i x|/K), hh]
    have hVT (i : Fin n) (u : ℝ) (hu : 0 < u) :
        (μ {x | u < V i x ^ a}).toReal ≤ Real.exp (1-u) := by
      let w := u ^ (1/(q : ℝ))
      have hw : 0 < w := Real.rpow_pos_of_pos hu _
      have hwq : w^q = u := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
          show 1/(q : ℝ)*(q : ℝ) = 1 by field_simp, Real.rpow_one]
      have hset : {x | u < V i x ^ a} = {x | K*w < |X i x|} := by
        ext x
        change u < V i x ^ a ↔ K*w < |X i x|
        rw [hVa, ← hwq, mul_comm K w, ← lt_div_iff₀ hK]
        constructor
        · intro hh
          by_contra! h
          exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity : 0 ≤ |X i x|/K) h q)) hh
        · exact fun h => pow_lt_pow_left₀ h hw.le hq0.ne'
      rw [hset]
      convert hTail i (K*w) (mul_pos hK hw) using 1
      rw [mul_comm K w, mul_div_cancel_right₀ _ hK.ne', hwq]
    have hW (i : Fin n) := hWeight μ (V i) (hV i) (hV0 i) (hVT i)
    have hY (i : Fin n) : Measurable (Y i) := (hV i).sub measurable_const
    have hYi (i : Fin n) : Integrable (Y i) μ := (hW i).1.sub (integrable_const _)
    have hYc (i : Fin n) : (∫ x, Y i x ∂μ) = 0 := by
      dsimp [Y]
      rw [integral_sub (hW i).1 (integrable_const _)]
      simp
    have hYind : iIndepFun Y μ :=
      hind.comp (fun i y => (|y|/K)^p - ∫ w, V i w ∂μ) (fun _ => by fun_prop)
    have hScale : 0 < K^p := pow_pos hK _
    have hsum (x : Ω) : (∑ i, Y i x) = centeredPowerSum μ X p x / K^p := by
      simp only [Y, V, div_pow, integral_div, centeredPowerSum, Finset.sum_div, sub_div]
    have hset : {x | t < |centeredPowerSum μ X p x|} =
        {x | t/K^p < |∑ i, Y i x|} := by
      ext x
      change t < |centeredPowerSum μ X p x| ↔ t/K^p < |∑ i, Y i x|
      rw [hsum, abs_div, abs_of_pos hScale, div_lt_div_iff_of_pos_right hScale]
    have hquad : (t/K^p)^2/(n : ℝ) = t^2/((n : ℝ)*K^(2*p)) := by
      rw [div_pow, Nat.mul_comm 2 p, pow_mul]
      ring
    rw [hset]
    have hh := hConc μ n Y hn hY hYind hYi hYc (fun i => (hW i).2.1)
      (fun i => (hW i).2.2) (t/K^p) (div_pos ht hScale)
    simpa only [measureReal_def, hquad, a] using hh
  · exact mo_gauss
