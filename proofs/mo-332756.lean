import OMAStatements.S_mo_332756
open OMA.S_mo_332756
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace Mo332756

lemma factorial_bound (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    calc
      2 ^ n * 2 * ((n + 1) * n.factorial) =
          (2 * n + 1 + 1) * (2 ^ n * n.factorial) := by ring
      _ ≤ (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by
        apply Nat.mul_le_mul_left
        exact ih.trans (Nat.le_mul_of_pos_left ((2 * n).factorial) (Nat.succ_pos _))

lemma cosh_chord (x y z a b : ℝ) (hz : z ^ 2 ≤ a * x ^ 2 + b * y ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.cosh z ≤ a * Real.cosh x + b * Real.cosh y := by
  apply hasSum_le _ (Real.hasSum_cosh z)
    (((Real.hasSum_cosh x).mul_left a).add ((Real.hasSum_cosh y).mul_left b))
  intro n
  simp only [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := (convexOn_pow (𝕜 := ℝ) n).2
    (show x ^ 2 ∈ Ici (0 : ℝ) from sq_nonneg x)
    (show y ^ 2 ∈ Ici (0 : ℝ) from sq_nonneg y) ha hb hab
  simpa only [pow_mul, smul_eq_mul] using (pow_le_pow_left₀ (sq_nonneg z) hz n).trans hc

lemma exp_series (r : ℝ) : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

lemma cosh_bound (r : ℝ) : Real.cosh r ≤ Real.exp (r ^ 2 / 2) := by
  apply hasSum_le _ (Real.hasSum_cosh r) (exp_series (r ^ 2 / 2))
  intro n
  rw [pow_mul, div_pow, div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast factorial_bound n

lemma geom {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (l t : ℝ) (hl : 0 < l) (ht : 0 ≤ t) (hy : ‖y‖ ≤ l) :
    Real.cosh (t * ‖x + y‖) ≤ Real.cosh (t * ‖x‖) * Real.cosh (t * l) +
      (Real.sinh (t * ‖x‖) * Real.sinh (t * l) / (‖x‖ * l)) * ⟪x, y⟫ := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_add, norm_zero, mul_zero, Real.cosh_zero, one_mul, Real.sinh_zero,
      zero_mul, zero_div, add_zero]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  have hp : 0 < ‖x‖ * l := mul_pos (norm_pos_iff.mpr hx) hl
  let c := ⟪x, y⟫ / (‖x‖ * l)
  have hi : |⟪x, y⟫| ≤ ‖x‖ * l :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
  have hc₁ : -1 ≤ c := by
    apply (le_div_iff₀ hp).2
    linarith [(abs_le.mp hi).1]
  have hc₂ : c ≤ 1 := by
    apply (div_le_iff₀ hp).2
    linarith [(abs_le.mp hi).2]
  have he : c * (‖x‖ * l) = ⟪x, y⟫ := div_mul_cancel₀ _ hp.ne'
  have hs : (t * ‖x + y‖) ^ 2 ≤
      ((1 + c) / 2) * (t * ‖x‖ + t * l) ^ 2 +
      ((1 - c) / 2) * (t * ‖x‖ - t * l) ^ 2 := by
    rw [mul_pow, norm_add_sq_real]
    have hsq : ‖y‖ ^ 2 ≤ l ^ 2 := by gcongr
    calc
      _ ≤ t ^ 2 * (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + l ^ 2) := by gcongr
      _ = _ := by rw [← he]; ring
  have h := cosh_chord (t * ‖x‖ + t * l) (t * ‖x‖ - t * l) (t * ‖x + y‖)
    ((1 + c) / 2) ((1 - c) / 2) hs
    (by linarith) (by linarith) (by ring)
  refine h.trans_eq ?_
  rw [Real.cosh_add, Real.cosh_sub]
  dsimp [c]
  ring

end Mo332756
namespace Mo332756

section
variable {Ω H : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ℱ : Filtration ℕ m} {f : ℕ → Ω → H}

noncomputable def weight (f : ℕ → Ω → H) (L t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-(t ^ 2 * L ^ 2 / 2) * (n : ℝ)) * Real.cosh (t * ‖f n ω‖)

set_option maxHeartbeats 800000 in
lemma weight_super (hf : Martingale f ℱ μ) (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t)
    (h0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L) :
    Supermartingale (weight f L t) ℱ μ := by
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ (n : ℝ) * L := by
    induction n with
    | zero => filter_upwards [h0] with ω hw; simp [hw]
    | succ n ih =>
      filter_upwards [ih, hd n] with ω h₁ h₂
      calc
        ‖f (n + 1) ω‖ = ‖f (n + 1) ω - f n ω + f n ω‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by push_cast; linarith)
  let C (n : ℕ) (ω : Ω) := Real.cosh (t * ‖f n ω‖)
  have hc (n : ℕ) : StronglyMeasurable[ℱ n] (C n) :=
    Real.continuous_cosh.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (hf.stronglyAdapted n).norm)
  have hci (n : ℕ) : Integrable (C n) μ := by
    apply Integrable.of_bound ((hc n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.cosh (t * ((n : ℝ) * L)))
    filter_upwards [hb n] with ω hω
    dsimp [C]
    rw [abs_of_nonneg (Real.cosh_pos _).le]
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]; gcongr)
  refine supermartingale_nat (fun n => stronglyMeasurable_const.mul (hc n)) (fun n => ?_) ?_
  · exact (hci n).const_mul _
  intro n
  let d : Ω → H := f (n + 1) - f n
  have hdi : Integrable d μ := (hf.integrable _).sub (hf.integrable _)
  have hd0 : μ[d | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hf.integrable (n+1)) (hf.integrable n) (ℱ n),
      hf.condExp_ae_eq (Nat.le_succ n), hf.condExp_ae_eq (le_refl n)] with ω h₁ h₂ h₃
    change μ[d | ℱ n] ω = 0
    rw [show μ[d | ℱ n] ω = _ from h₁]
    simp [Pi.sub_apply, h₂, h₃]
  let g (ω : Ω) := (Real.sinh (t * ‖f n ω‖) * Real.sinh (t * L) /
    (‖f n ω‖ * L)) • f n ω
  have hg : StronglyMeasurable[ℱ n] g := by
    have hn := (hf.stronglyAdapted n).norm
    exact (((Real.continuous_sinh.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul hn)).mul stronglyMeasurable_const).div
      (hn.mul stronglyMeasurable_const)).smul (hf.stronglyAdapted n)
  let J (ω : Ω) := ⟪g ω, d ω⟫
  have hj : Integrable J μ := by
    apply Integrable.of_bound (((hg.mono (ℱ.le n)).inner
      ((hf.stronglyAdapted (n+1)).mono (ℱ.le (n+1)) |>.sub
        ((hf.stronglyAdapted n).mono (ℱ.le n)))).aestronglyMeasurable)
      (Real.sinh (t * ((n : ℝ) * L)) * Real.sinh (t * L))
    filter_upwards [hb n, hd n] with ω hω hdω
    rw [Real.norm_eq_abs]
    apply (abs_real_inner_le_norm (g ω) (d ω)).trans
    have hpos : 0 ≤ Real.sinh (t * ‖f n ω‖) * Real.sinh (t * L) :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.sinh_nonneg_iff.mpr (by positivity))
    have hg₁ : ‖g ω‖ ≤ Real.sinh (t * ‖f n ω‖) * Real.sinh (t * L) / L := by
      by_cases hz : ‖f n ω‖ = 0
      · simp [g, hz]
      · dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos (by positivity))]
        apply le_of_eq
        field_simp
    calc
      _ ≤ (Real.sinh (t * ‖f n ω‖) * Real.sinh (t * L) / L) * L :=
        mul_le_mul hg₁ hdω (norm_nonneg _) (by positivity)
      _ = Real.sinh (t * ‖f n ω‖) * Real.sinh (t * L) := div_mul_cancel₀ _ hL.ne'
      _ ≤ _ := by
        gcongr
        exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hω ht)
  have hj0 : μ[J | ℱ n] =ᵐ[μ] 0 := by
    have he := condExp_bilin_of_stronglyMeasurable_left
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) hg hj hdi
    filter_upwards [he, hd0] with ω h₁ h₂
    change _ = 0
    exact h₁.trans (by simp [h₂])
  let A := fun ω => C n ω * Real.cosh (t * L)
  have ha : StronglyMeasurable[ℱ n] A := (hc n).mul stronglyMeasurable_const
  have hai : Integrable A μ := (hci n).mul_const _
  have hstep : C (n+1) ≤ᵐ[μ] A + J := by
    filter_upwards [hd n] with ω hω
    have he := geom (f n ω) (d ω) L t hL ht hω
    simpa [C, A, J, g, d, real_inner_smul_left, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc] using he
  have hce : μ[C (n+1) | ℱ n] ≤ᵐ[μ] A := by
    filter_upwards [condExp_mono (m := ℱ n) (hci (n+1)) (hai.add hj) hstep,
      condExp_add hai hj (ℱ n), hj0] with ω h₁ h₂ h₃
    rw [condExp_of_stronglyMeasurable (ℱ.le n) ha hai] at h₂
    simpa [h₂, Pi.add_apply, h₃] using h₁
  let e (k : ℕ) := Real.exp (-(t ^ 2 * L ^ 2 / 2) * (k : ℝ))
  have hs : weight f L t (n+1) = e (n+1) • C (n+1) := rfl
  rw [hs]
  filter_upwards [condExp_smul (e (n+1)) (C (n+1)) (ℱ n), hce] with ω h₁ h₂
  change μ[e (n+1) • C (n+1) | ℱ n] ω ≤ e n * C n ω
  rw [h₁]
  change e (n+1) * μ[C (n+1) | ℱ n] ω ≤ _
  calc
    _ ≤ e (n+1) * A ω := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    _ = C n ω * (e (n+1) * Real.cosh (t * L)) := by dsimp [A]; ring
    _ ≤ C n ω * (e (n+1) * Real.exp (t ^ 2 * L ^ 2 / 2)) := by
      gcongr
      simpa only [mul_pow] using cosh_bound (t * L)
    _ = _ := by
      dsimp [e]
      rw [← Real.exp_add, Nat.cast_succ, mul_comm (C n ω)]
      congr 2
      ring

end
end Mo332756
namespace Mo332756

section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ}

def hit (M : ℕ → Ω → ℝ) (b : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ i ≤ k, b ≤ M i ω}

lemma hit_mono (M : ℕ → Ω → ℝ) (b : ℝ) : Monotone (hit M b) := by
  intro i j hij ω hw
  obtain ⟨k, hk, h⟩ := hw
  exact ⟨k, hk.trans hij, h⟩

lemma hit_meas (hM : Supermartingale M ℱ μ) (b : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (hit M b k) := by
  have he : hit M b k = ⋃ i : {i : ℕ // i ≤ k}, {ω | b ≤ M i ω} := by
    ext ω
    simp [hit]
  rw [he]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    ((hM.stronglyAdapted i).mono (ℱ.mono i.property)).measurable

open Classical in
noncomputable def held (M : ℕ → Ω → ℝ) (b : ℝ) : ℕ → Ω → ℝ
  | 0 => M 0
  | k + 1 => fun ω => if ω ∈ hit M b k then held M b k ω else M (k + 1) ω

lemma held_eq (b : ℝ) (k : ℕ) (ω : Ω) (h : ω ∉ hit M b k) :
    held M b k ω = M k ω := by
  cases k with
  | zero => rfl
  | succ k => simp [held, show ω ∉ hit M b k from
      fun hm => h (hit_mono M b (Nat.le_succ k) hm)]

lemma held_bound (b : ℝ) (k : ℕ) (ω : Ω) (h : ω ∈ hit M b k) :
    b ≤ held M b k ω := by
  induction k with
  | zero => simpa [hit, held] using h
  | succ k ih =>
    by_cases hw : ω ∈ hit M b k
    · simpa [held, hw] using ih hw
    · obtain ⟨i, hi, hb⟩ := h
      have he : i = k + 1 := by
        by_contra hn
        exact hw ⟨i, by omega, hb⟩
      simpa [held, hw, he] using hb

set_option maxHeartbeats 600000 in
lemma maximal (hM : Supermartingale M ℱ μ) (hn : ∀ k ω, 0 ≤ M k ω)
    (h0 : M 0 =ᵐ[μ] 1) (b : ℝ) (hb : 0 < b) (k : ℕ) :
    μ (hit M b k) ≤ ENNReal.ofReal (1 / b) := by
  classical
  have hm (j : ℕ) := (ℱ.le j) _ (hit_meas hM b j)
  have he (j : ℕ) : Integrable (held M b j) μ ∧ ∫ ω, held M b j ω ∂μ ≤ 1 := by
    induction j with
    | zero =>
      refine ⟨hM.integrable 0, ?_⟩
      change ∫ ω, M 0 ω ∂μ ≤ 1
      rw [integral_congr_ae h0]
      simp
    | succ j ih =>
      let S := hit M b j
      have hS : MeasurableSet S := hm j
      have hSm : MeasurableSet[ℱ j] S := hit_meas hM b j
      have he₁ : held M b (j+1) = S.piecewise (held M b j) (M (j+1)) := rfl
      have he₂ : S.piecewise (held M b j) (M j) = held M b j := by
        funext ω
        by_cases hw : ω ∈ S
        · simp [Set.piecewise, hw]
        · simp [Set.piecewise, hw, held_eq b j ω hw]
      refine ⟨he₁ ▸ ?_, ?_⟩
      · exact Integrable.piecewise hS ih.1.integrableOn (hM.integrable _).integrableOn
      rw [he₁, integral_piecewise hS ih.1.integrableOn (hM.integrable _).integrableOn]
      have hle : ∫ ω in Sᶜ, M (j+1) ω ∂μ ≤ ∫ ω in Sᶜ, M j ω ∂μ := hM.setIntegral_le (Nat.le_succ j) hSm.compl
      calc
        _ ≤ (∫ ω in S, held M b j ω ∂μ) + ∫ ω in Sᶜ, M j ω ∂μ := add_le_add_right hle _
        _ = ∫ ω, held M b j ω ∂μ := by
          rw [← integral_piecewise hS ih.1.integrableOn (hM.integrable _).integrableOn, he₂]
        _ ≤ 1 := ih.2
  have hp (ω : Ω) : 0 ≤ held M b k ω := by
    by_cases hw : ω ∈ hit M b k
    · exact hb.le.trans (held_bound b k ω hw)
    · rw [held_eq b k ω hw]
      exact hn k ω
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hp) (he k).1 b
  have hr : μ {ω | b ≤ held M b k ω} ≤ ENNReal.ofReal (1 / b) := by
    have hh := (le_div_iff₀ hb).2 (by simpa [mul_comm] using hmk.trans (he k).2)
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)) ▸ ENNReal.ofReal_le_ofReal hh
  exact (measure_mono (fun ω hw => held_bound b k ω hw)).trans hr

lemma maximal_all (hM : Supermartingale M ℱ μ) (hn : ∀ k ω, 0 ≤ M k ω)
    (h0 : M 0 =ᵐ[μ] 1) (b : ℝ) (hb : 0 < b) :
    μ {ω | ∃ k, b ≤ M k ω} ≤ ENNReal.ofReal (1 / b) := by
  have he : {ω | ∃ k, b ≤ M k ω} = ⋃ k, hit M b k := by
    ext ω
    constructor
    · rintro ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨k, k, le_rfl, hk⟩
    · intro hw
      obtain ⟨k, i, hi, hh⟩ := mem_iUnion.mp hw
      exact ⟨i, hh⟩
  rw [he, (hit_mono M b).measure_iUnion]
  exact iSup_le (maximal hM hn h0 b hb)

end
end Mo332756
namespace Mo332756

section
variable {Ω H : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ℱ : Filtration ℕ m} {f : ℕ → Ω → H}

lemma weight_nonneg (L t : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ weight f L t n ω :=
  mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

lemma weight_zero (L t : ℝ) (h0 : ∀ᵐ ω ∂μ, f 0 ω = 0) :
    weight f L t 0 =ᵐ[μ] 1 := by
  filter_upwards [h0] with ω hw
  simp [weight, hw]

lemma weight_lower (L t z : ℝ) (n : ℕ) (ω : Ω)
    (hz : z ≤ t * ‖f n ω‖ - (t ^ 2 * L ^ 2 / 2) * (n : ℝ)) :
    Real.exp z / 2 ≤ weight f L t n ω := by
  calc
    _ ≤ Real.exp (-(t ^ 2 * L ^ 2 / 2) * (n : ℝ) + t * ‖f n ω‖) / 2 := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [Real.exp_add, mul_div_assoc, weight]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(t * ‖f n ω‖))]

lemma inverse_threshold (z : ℝ) : 1 / (Real.exp z / 2) = 2 * Real.exp (-z) := by
  rw [Real.exp_neg]
  field_simp

lemma tail (hf : Martingale f ℱ μ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (h0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    (N : ℕ) (hN : 1 ≤ N) :
    μ {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)} ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) := by
  let t := ε / L ^ 2
  let q := ε ^ 2 / (2 * L ^ 2)
  let z := (N : ℝ) * q
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hM := weight_super hf L t hL ht h0 hd
  have hm := maximal_all hM (weight_nonneg L t) (weight_zero L t h0)
    (Real.exp z / 2) (by positivity)
  have he : 2 * Real.exp (-z) = 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2)) := by
    congr 2
    dsimp [z, q]
    ring
  rw [inverse_threshold, he] at hm
  refine (measure_mono ?_).trans hm
  intro ω hw
  obtain ⟨n, hn, hh⟩ := hw
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnorm := (le_div_iff₀ hn₀).1 hh
  refine ⟨n, weight_lower L t z n ω ?_⟩
  have heq : t * (ε * (n : ℝ)) - (t ^ 2 * L ^ 2 / 2) * (n : ℝ) =
      (n : ℝ) * q := by
    dsimp [t, q]
    field_simp
    <;> ring
  calc
    z ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (by dsimp [q]; positivity)
    _ = _ := heq.symm
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left hnorm ht) _

lemma finite_tail (hf : Martingale f ℱ μ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (h0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    (N : ℕ) (hN : 1 ≤ N) :
    μ {ω | ∃ n ≤ N, ε ≤ ‖f n ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2))) := by
  have hn₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let t := ε / ((N : ℝ) * L ^ 2)
  let z := ε ^ 2 / (2 * (N : ℝ) * L ^ 2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hM := weight_super hf L t hL ht h0 hd
  have hm := maximal hM (weight_nonneg L t) (weight_zero L t h0)
    (Real.exp z / 2) (by positivity) N
  rw [inverse_threshold, show -z = -ε ^ 2 / (2 * (N : ℝ) * L ^ 2) by
    dsimp [z]; ring] at hm
  refine (measure_mono ?_).trans hm
  intro ω hw
  obtain ⟨n, hn, hh⟩ := hw
  refine ⟨n, hn, weight_lower L t z n ω ?_⟩
  calc
    z = t * ε - (t ^ 2 * L ^ 2 / 2) * (N : ℝ) := by
      dsimp [z, t]
      field_simp
      <;> ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hh ht)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity))

lemma survival (hf : Martingale f ℱ μ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (h0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    (N : ℕ) (hN : 1 ≤ N) :
    ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) ≤
      μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε} := by
  let E : Set Ω := {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)}
  have hm : MeasurableSet E := by
    have he : E = ⋃ n : {n : ℕ // N ≤ n}, {ω | ε ≤ ‖f n ω‖ / (n : ℝ)} := by
      ext ω
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (((hf.stronglyAdapted n).mono (ℱ.le n)).norm.measurable.div_const _)
  have he : {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε} = Eᶜ := by
    ext ω
    simp [E, not_le]
  rw [he, measure_compl hm (measure_ne_top μ E), measure_univ,
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left (tail hf L ε hL hε h0 hd N hN) 1

end
end Mo332756

theorem OMA.solution : type_of% @OMA.S_mo_332756.main := by
  intro Ω H m μ hμ hH hI hC ℱ f L hL hf h0 hd N ε hN hε
  refine ⟨Mo332756.tail hf L ε hL hε h0 hd N hN,
    Mo332756.survival hf L ε hL hε h0 hd N hN, ?_,
    Mo332756.finite_tail hf L ε hL hε h0 hd N hN⟩
  have hs := Mo332756.survival hf L 1 hL zero_lt_one h0 hd N hN
  simp only [one_pow, mul_one] at hs
  exact hs.trans (measure_mono (fun ω hw n hn => (hw n hn).le))
