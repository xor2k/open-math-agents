import OMAReductions.R_mo_331892_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof that `1/4 + (r * π / log u)^2` lies in the fraction field of the Kontsevich--Zagier
periods for any `r : ℚ` and real quadratic unit `u > 1` satisfying `u^2 - a u + b = 0` with
`b ∈ {1, -1}`.

Write `1/4 + (r * π / log u)^2 = P / Q` with
* `P = (log u)^2 + (2 * r * π)^2`,
* `Q = 4 * (log u)^2 > 0`.

Since `u > 1` and `b ∈ {1, -1}`, the identity `a x - x^2 - b = (u - x) (x - b / u)` shows that
`x ∈ Ioo 1 u ↔ 0 < x - 1 ∧ 0 < a x - x^2 - b`, so `Ioo 1 u` is rationally semialgebraic.
Realizing `(log u)^2` as the 3D volume of
`S₁ = {(x₀, x₁, x₂) | x₀, x₁ ∈ Ioo 1 u, 0 < x₂ < 1 / (x₀ x₁)}`
and (for `r ≠ 0`) `(2 r π)^2 = 64 r^2 (π / 4)^2` as the 3D volume of the disjoint set
`S₂ = {(x₀, x₁, x₂) | x₀, x₁ ∈ Ioo 0 1, 0 < x₂ < 64 r^2 / ((1 + x₀^2)(1 + x₁^2))}`
gives `IsRealPeriod Q` (from `S₁` with integrand `4`) and `IsRealPeriod P` (from `S₁ ∪ S₂`
with integrand `1`, or `S₁` alone when `r = 0`).
-/

section QuadraticUnitPeriods

open Set MeasureTheory
open OMA.S_mo_331892

private lemma isRealPeriod_zero : IsRealPeriod 0 := by
  refine ⟨0, ∅, 0, 1, ?_, ?_, integrableOn_empty, by simp⟩
  exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · intro x hx; exact hx.elim

private lemma isPeriod_of_isRealPeriod {x : ℝ} (hx : IsRealPeriod x) : IsPeriod (x : ℂ) :=
  ⟨by simpa using hx, by simpa using isRealPeriod_zero⟩

/-- Measure-preserving equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ`. -/
private noncomputable def fin3MeasEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
    (MeasurableEquiv.refl ℝ).prodCongr <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans <|
        (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma fin3MeasEquiv_apply (x : Fin 3 → ℝ) :
    fin3MeasEquiv x = (x 0, x 1, x 2) := rfl

private lemma fin3MeasEquiv_volume_preserving :
    MeasurePreserving fin3MeasEquiv (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h3 := volume_preserving_funUnique (Fin 1) ℝ
  exact ((MeasurePreserving.id _).prod (h2.trans ((MeasurePreserving.id _).prod h3))).comp h1

/-- Volume of the 3D hyperbolic region
`S = {x : Fin 3 → ℝ | x 0 ∈ Ioo α β ∧ x 1 ∈ Ioo α β ∧ 0 < x 2 ∧ x 2 * D (x 0) * D (x 1) < K}`. -/
private lemma volume_hyp3 {α β K : ℝ} {D : ℝ → ℝ}
    (hαβ : α < β) (hK : 0 < K) (hD_cont : Continuous D)
    (hD_pos : ∀ t ∈ Icc α β, 0 < D t) :
    let S : Set (Fin 3 → ℝ) :=
      {x | x 0 ∈ Ioo α β ∧ x 1 ∈ Ioo α β ∧ 0 < x 2 ∧ x 2 * D (x 0) * D (x 1) < K}
    MeasurableSet S ∧ volume S = ENNReal.ofReal (K * (∫ t in Ioo α β, 1 / D t) ^ 2) ∧
      volume S ≠ ⊤ := by
  intro S
  let T : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Ioo α β ∧ p.2.1 ∈ Ioo α β ∧ 0 < p.2.2 ∧ p.2.2 * D p.1 * D p.2.1 < K}
  have hT_eq : T = fin3MeasEquiv.symm ⁻¹' S := by
    ext ⟨a, b, c⟩
    simp only [T, S, mem_preimage, mem_ofPred_eq]
    have heq : fin3MeasEquiv (fin3MeasEquiv.symm (a, b, c)) = (a, b, c) :=
      fin3MeasEquiv.apply_symm_apply _
    rw [fin3MeasEquiv_apply] at heq
    have h0 : fin3MeasEquiv.symm (a, b, c) 0 = a := congrArg Prod.fst heq
    have h1 : fin3MeasEquiv.symm (a, b, c) 1 = b := congrArg (fun p => p.2.1) heq
    have h2 : fin3MeasEquiv.symm (a, b, c) 2 = c := congrArg (fun p => p.2.2) heq
    simp [h0, h1, h2]
  have hS_eq : S = fin3MeasEquiv ⁻¹' T := by
    ext x
    simp [T, S, fin3MeasEquiv_apply]
  have hT_meas : MeasurableSet T := by
    have h_op : IsOpen T := by
      refine isOpen_Ioo.preimage continuous_fst |>.inter ?_
      refine (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter ?_
      refine (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter ?_
      exact isOpen_lt
        (((continuous_snd.comp continuous_snd).mul (hD_cont.comp continuous_fst)).mul
          (hD_cont.comp (continuous_fst.comp continuous_snd)))
        continuous_const
    exact h_op.measurableSet
  have hS_meas : MeasurableSet S := hS_eq ▸ fin3MeasEquiv.measurable hT_meas
  have hvol_eq : volume S = volume T := by
    rw [hS_eq]
    exact fin3MeasEquiv_volume_preserving.measure_preimage hT_meas.nullMeasurableSet
  -- Compute `volume T` by Tonelli's theorem.
  have hslice : ∀ a b : ℝ,
      volume {c : ℝ | (a, b, c) ∈ T} =
        if a ∈ Ioo α β ∧ b ∈ Ioo α β then ENNReal.ofReal (K / (D a * D b)) else 0 := by
    intro a b
    by_cases hab : a ∈ Ioo α β ∧ b ∈ Ioo α β
    · rw [if_pos hab]
      have hDa : 0 < D a := hD_pos a (Ioo_subset_Icc_self hab.1)
      have hDb : 0 < D b := hD_pos b (Ioo_subset_Icc_self hab.2)
      have hDab : 0 < D a * D b := mul_pos hDa hDb
      have hset : {c : ℝ | (a, b, c) ∈ T} = Ioo 0 (K / (D a * D b)) := by
        ext c
        simp only [T, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨_, _, hc0, hlt⟩
          exact ⟨hc0, (lt_div_iff₀ hDab).2 (by linarith)⟩
        · rintro ⟨hc0, hlt⟩
          exact ⟨hab.1, hab.2, hc0, by have := (lt_div_iff₀ hDab).1 hlt; linarith⟩
      rw [hset, Real.volume_Ioo, sub_zero]
    · rw [if_neg hab]
      have hset : {c : ℝ | (a, b, c) ∈ T} = ∅ := by
        ext c; simp only [T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨ha, hb, _, _⟩; exact hab ⟨ha, hb⟩
      rw [hset, measure_empty]
  have hvol_T : volume T = ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      (if a ∈ Ioo α β ∧ b ∈ Ioo α β then ENNReal.ofReal (K / (D a * D b)) else 0) := by
    have hT_ind : (volume : Measure (ℝ × ℝ × ℝ)) T =
        ∫⁻ p : ℝ × ℝ × ℝ, T.indicator (fun _ => (1 : ENNReal)) p
          ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
      have : (volume : Measure (ℝ × ℝ × ℝ)) =
          (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        simp [Measure.volume_eq_prod]
      rw [← this, lintegral_indicator hT_meas, setLIntegral_one]
    rw [hT_ind, lintegral_prod _ (measurable_const.indicator hT_meas).aemeasurable]
    refine lintegral_congr (fun a => ?_)
    have hTa_meas : MeasurableSet {q : ℝ × ℝ | (a, q) ∈ T} :=
      measurable_prodMk_left hT_meas
    change ∫⁻ (y : ℝ × ℝ), ((T.indicator (fun _ => (1 : ENNReal))) ∘ Prod.mk a) y ∂volume.prod volume = _
    rw [lintegral_prod _ ((measurable_const.indicator hT_meas).comp measurable_prodMk_left).aemeasurable]
    refine lintegral_congr (fun b => ?_)
    have hTab_meas : MeasurableSet {c : ℝ | (a, b, c) ∈ T} :=
      measurable_prodMk_left hTa_meas
    have h_eq : (fun c : ℝ => ((T.indicator (fun _ => (1 : ENNReal))) ∘ Prod.mk a) (b, c)) =
        {c : ℝ | (a, b, c) ∈ T}.indicator (fun _ => (1 : ENNReal)) := by
      ext c; by_cases h : (a, b, c) ∈ T <;> simp [Set.indicator, h]
    rw [h_eq, lintegral_indicator hTab_meas, setLIntegral_one, hslice a b]
  have hcont_inv : ContinuousOn (fun t => 1 / D t) (Icc α β) :=
    continuousOn_const.div hD_cont.continuousOn (fun t ht => (hD_pos t ht).ne')
  have hint_inv : IntegrableOn (fun t => 1 / D t) (Ioo α β) :=
    (hcont_inv.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnonneg_inv : ∀ᵐ t ∂(volume.restrict (Ioo α β)), 0 ≤ 1 / D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg zero_le_one (hD_pos t (Ioo_subset_Icc_self ht)).le
  have hlint_inv : (∫⁻ t in Ioo α β, ENNReal.ofReal (1 / D t)) =
      ENNReal.ofReal (∫ t in Ioo α β, 1 / D t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_inv hnonneg_inv]
  have hvol_calc : volume T = ENNReal.ofReal (K * (∫ t in Ioo α β, 1 / D t) ^ 2) := by
    rw [hvol_T]
    have hinner : ∀ a : ℝ,
        (∫⁻ b : ℝ, if a ∈ Ioo α β ∧ b ∈ Ioo α β then ENNReal.ofReal (K / (D a * D b)) else 0) =
        if a ∈ Ioo α β then
          ENNReal.ofReal K * ENNReal.ofReal (1 / D a) * ∫⁻ b in Ioo α β, ENNReal.ofReal (1 / D b)
        else 0 := by
      intro a
      by_cases ha : a ∈ Ioo α β
      · rw [if_pos ha]
        have h1 : (fun b : ℝ => if a ∈ Ioo α β ∧ b ∈ Ioo α β then ENNReal.ofReal (K / (D a * D b)) else 0) =
            (Ioo α β).indicator (fun b => ENNReal.ofReal K * ENNReal.ofReal (1 / D a) * ENNReal.ofReal (1 / D b)) := by
          ext b
          by_cases hb : b ∈ Ioo α β
          · simp only [ha, hb, and_self, ↓reduceIte, indicator_of_mem]
            rw [← ENNReal.ofReal_mul hK.le,
                ← ENNReal.ofReal_mul (mul_nonneg hK.le (div_nonneg zero_le_one (hD_pos a (Ioo_subset_Icc_self ha)).le))]
            congr 1; ring
          · simp [hb]
        rw [h1, lintegral_indicator measurableSet_Ioo,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      · simp [ha]
    simp_rw [hinner]
    have houter : (fun a : ℝ => if a ∈ Ioo α β then
        ENNReal.ofReal K * ENNReal.ofReal (1 / D a) * ∫⁻ b in Ioo α β, ENNReal.ofReal (1 / D b)
        else 0) =
        (Ioo α β).indicator (fun a => (ENNReal.ofReal K * ∫⁻ b in Ioo α β, ENNReal.ofReal (1 / D b)) *
          ENNReal.ofReal (1 / D a)) := by
      ext a
      by_cases ha : a ∈ Ioo α β <;> simp [ha, mul_comm, mul_left_comm, mul_assoc]
    rw [houter, lintegral_indicator measurableSet_Ioo]
    rw [lintegral_const_mul' _ _ (by
      rw [hlint_inv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    rw [hlint_inv]
    rw [← ENNReal.ofReal_mul hK.le]
    have hint_nn : 0 ≤ ∫ t in Ioo α β, 1 / D t := setIntegral_nonneg measurableSet_Ioo
      (fun t ht => div_nonneg zero_le_one (hD_pos t (Ioo_subset_Icc_self ht)).le)
    rw [← ENNReal.ofReal_mul (mul_nonneg hK.le hint_nn)]
    congr 1; ring
  refine ⟨hS_meas, hvol_eq.trans hvol_calc, ?_⟩
  rw [hvol_eq, hvol_calc]
  exact ENNReal.ofReal_ne_top

private lemma integral_one_div_Ioo_log {u : ℝ} (hu : 1 < u) :
    ∫ t in Ioo 1 u, 1 / t = Real.log u := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
  have := integral_one_div_of_pos (a := (1 : ℝ)) (b := u) zero_lt_one (by linarith)
  simpa [Real.log_one] using this

private lemma integral_one_div_one_add_sq_Ioo :
    ∫ t in Ioo 0 1, 1 / (1 + t ^ 2) = Real.pi / 4 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero]

private lemma mem_Ioo_unit_iff {u : ℝ} {a b : ℤ} (hu : 1 < u) (hb : b = 1 ∨ b = -1)
    (hroot : u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0) (x : ℝ) :
    x ∈ Ioo 1 u ↔ 0 < x - 1 ∧ 0 < (a : ℝ) * x - x ^ 2 - (b : ℝ) := by
  have hu0 : u ≠ 0 := by linarith
  have ha : (a : ℝ) = u + (b : ℝ) / u := by
    field_simp
    linarith
  have hfac : (a : ℝ) * x - x ^ 2 - (b : ℝ) = (u - x) * (x - (b : ℝ) / u) := by
    rw [ha]; field_simp; ring
  have hbu : (b : ℝ) / u < 1 := by
    rw [div_lt_one (by linarith : 0 < u)]
    rcases hb with rfl | rfl <;> norm_num <;> linarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  · rintro ⟨h1, h2⟩
    have hx1 : 1 < x := by linarith
    refine ⟨hx1, ?_⟩
    rw [hfac] at h2
    have hpos : 0 < x - (b : ℝ) / u := by linarith
    have : 0 < u - x := pos_of_mul_pos_left h2 hpos.le
    linarith

private lemma eval_X_fin3 (i : Fin 3) (x : Fin 3 → ℝ) :
    polyValue (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ) x = x i := by
  simp [polyValue]

private lemma eval_C_fin3 (c : ℚ) (x : Fin 3 → ℝ) :
    polyValue (MvPolynomial.C c : MvPolynomial (Fin 3) ℚ) x = (c : ℝ) := by
  simp [polyValue]

private lemma eval_sub_fin3 (p q : MvPolynomial (Fin 3) ℚ) (x : Fin 3 → ℝ) :
    polyValue (p - q) x = polyValue p x - polyValue q x := by
  simp [polyValue]

private lemma eval_add_fin3 (p q : MvPolynomial (Fin 3) ℚ) (x : Fin 3 → ℝ) :
    polyValue (p + q) x = polyValue p x + polyValue q x := by
  simp [polyValue]

private lemma eval_mul_fin3 (p q : MvPolynomial (Fin 3) ℚ) (x : Fin 3 → ℝ) :
    polyValue (p * q) x = polyValue p x * polyValue q x := by
  simp [polyValue]

private lemma eval_pow_fin3 (p : MvPolynomial (Fin 3) ℚ) (k : ℕ) (x : Fin 3 → ℝ) :
    polyValue (p ^ k) x = polyValue p x ^ k := by
  simp [polyValue]

end QuadraticUnitPeriods

theorem OMA.solution : OMA.R_mo_331892_R1.H1 := by
  intro r u a b hu _ hb hroot
  open OMA.S_mo_331892 Set MeasureTheory in
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  -- Defining polynomial finsets for S₁ and S₂ in ℝ³.
  let X0 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let qa : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (a : ℚ)
  let qb : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (b : ℚ)
  let F1 : Finset (MvPolynomial (Fin 3) ℚ) :=
    {X0 - 1, qa * X0 - X0 ^ 2 - qb,
     X1 - 1, qa * X1 - X1 ^ 2 - qb,
     X2, 1 - X2 * X0 * X1}
  let S₁ : Set (Fin 3 → ℝ) :=
    {x | x 0 ∈ Ioo 1 u ∧ x 1 ∈ Ioo 1 u ∧ 0 < x 2 ∧ x 2 * x 0 * x 1 < 1}
  have hS₁_eq : S₁ = {x | (∀ p ∈ (∅ : Finset (MvPolynomial (Fin 3) ℚ)), polyValue p x = 0) ∧
      ∀ p ∈ F1, 0 < polyValue p x} := by
    ext x
    simp only [S₁, F1, mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, eval_sub_fin3, eval_mul_fin3, eval_pow_fin3, eval_X_fin3, eval_C_fin3,
      show ∀ x : Fin 3 → ℝ, polyValue (1 : MvPolynomial (Fin 3) ℚ) x = 1 from fun x => by simp [polyValue],
      X0, X1, X2, qa, qb]
    simp only [show ((a : ℚ) : ℝ) = (a : ℝ) by norm_cast,
               show ((b : ℚ) : ℝ) = (b : ℝ) by norm_cast]
    rw [mem_Ioo_unit_iff hu hb hroot (x 0), mem_Ioo_unit_iff hu hb hroot (x 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, by linarith⟩
  obtain ⟨hS₁_meas, hS₁_vol, hS₁_fin⟩ :=
    volume_hyp3 (D := fun t : ℝ => t) hu zero_lt_one continuous_id (fun t ht => by linarith [ht.1])
  have hS₁_int : ∫ x in S₁, (1 : ℝ) = Real.log u ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hS₁_vol,
        ENNReal.toReal_ofReal (by positivity), one_mul, integral_one_div_Ioo_log hu]
  have hS₁_rsa : IsRationalSemialgebraic S₁ := by
    refine ⟨1, fun _ => ∅, fun _ => F1, ?_⟩
    ext x; simp [hS₁_eq]
  have hS₁_integrable : IntegrableOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) S₁ :=
    integrableOn_const (hs := hS₁_fin.lt_top.ne)
  -- Q = 4 * (log u)^2 is a real period via S₁ and integrand p = 4, q = 1.
  let Q : ℝ := 4 * Real.log u ^ 2
  have hQ_pos : 0 < Q := by positivity
  have hQ_period : IsRealPeriod Q := by
    refine ⟨3, S₁, MvPolynomial.C 4, 1, hS₁_rsa, ?_, ?_, ?_⟩
    · intro x _; simp [polyValue]
    · have : (fun x : Fin 3 → ℝ => polyValue (MvPolynomial.C 4) x / polyValue 1 x) = fun _ => (4 : ℝ) := by
        ext x; simp [polyValue]
      rw [this]
      exact integrableOn_const (hs := hS₁_fin.lt_top.ne)
    · have : (fun x : Fin 3 → ℝ => polyValue (MvPolynomial.C 4) x / polyValue 1 x) = fun _ => (4 : ℝ) := by
        ext x; simp [polyValue]
      rw [this, setIntegral_const, smul_eq_mul, show (volume.real S₁) = ∫ x in S₁, (1 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, mul_one], hS₁_int]
      dsimp only [Q]; ring
  -- P = (log u)^2 + (2 * r * π)^2 is a real period.
  let P : ℝ := Real.log u ^ 2 + (2 * (r : ℝ) * Real.pi) ^ 2
  have hP_period : IsRealPeriod P := by
    by_cases hr : r = 0
    · have hP_eq : P = Real.log u ^ 2 := by simp [P, hr]
      rw [hP_eq]
      refine ⟨3, S₁, 1, 1, hS₁_rsa, ?_, ?_, ?_⟩
      · intro x _; simp [polyValue]
      · simpa [polyValue] using hS₁_integrable
      · simpa [polyValue] using hS₁_int.symm
    · let Kq : ℚ := 64 * r ^ 2
      have hKr_pos : 0 < (Kq : ℝ) := by
        have : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hr)
        dsimp only [Kq]; push_cast; linarith
      let F2 : Finset (MvPolynomial (Fin 3) ℚ) :=
        {X0, 1 - X0, X1, 1 - X1, X2, MvPolynomial.C Kq - X2 * (1 + X0 ^ 2) * (1 + X1 ^ 2)}
      let S₂ : Set (Fin 3 → ℝ) :=
        {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 ∧ 0 < x 2 ∧ x 2 * (1 + x 0 ^ 2) * (1 + x 1 ^ 2) < (Kq : ℝ)}
      have hS₂_eq : S₂ = {x | (∀ p ∈ (∅ : Finset (MvPolynomial (Fin 3) ℚ)), polyValue p x = 0) ∧
          ∀ p ∈ F2, 0 < polyValue p x} := by
        ext x
        simp only [S₂, F2, mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq, eval_sub_fin3, eval_add_fin3, eval_mul_fin3, eval_pow_fin3, eval_X_fin3,
          eval_C_fin3,
          show ∀ x : Fin 3 → ℝ, polyValue (1 : MvPolynomial (Fin 3) ℚ) x = 1 from fun x => by simp [polyValue],
          mem_Ioo, X0, X1, X2]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
          exact ⟨h1, by linarith, h3, by linarith, h5, by linarith⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩, h5, by linarith⟩
      obtain ⟨hS₂_meas, hS₂_vol, hS₂_fin⟩ :=
        volume_hyp3 (D := fun t : ℝ => 1 + t ^ 2) (by norm_num : (0 : ℝ) < 1) hKr_pos
          (continuous_const.add (continuous_pow 2)) (fun t _ => by positivity)
      have hS₂_int : ∫ x in S₂, (1 : ℝ) = (2 * (r : ℝ) * Real.pi) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hS₂_vol,
            ENNReal.toReal_ofReal (by positivity), integral_one_div_one_add_sq_Ioo]
        dsimp only [Kq]; push_cast; ring
      have hS₂_integrable : IntegrableOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) S₂ :=
        integrableOn_const (hs := hS₂_fin.lt_top.ne)
      have hdisj : Disjoint S₁ S₂ := by
        refine Set.disjoint_left.2 ?_
        rintro x ⟨hx1, _⟩ ⟨hx2, _⟩
        linarith [hx1.1, hx2.2]
      have hU_rsa : IsRationalSemialgebraic (S₁ ∪ S₂) := by
        refine ⟨2, fun _ => ∅, ![F1, F2], ?_⟩
        ext x
        simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hS₁_eq, hS₂_eq]
      refine ⟨3, S₁ ∪ S₂, 1, 1, hU_rsa, ?_, ?_, ?_⟩
      · intro x _; simp [polyValue]
      · simpa [polyValue] using hS₁_integrable.union hS₂_integrable
      · simp only [show ∀ x : Fin 3 → ℝ, polyValue (1 : MvPolynomial (Fin 3) ℚ) x = 1 from
            fun x => by simp [polyValue], div_one]
        rw [setIntegral_union hdisj hS₂_meas hS₁_integrable hS₂_integrable, hS₁_int, hS₂_int]
  refine ⟨(P : ℂ), (Q : ℂ), isPeriod_of_isRealPeriod hP_period, isPeriod_of_isRealPeriod hQ_period,
    by exact_mod_cast hQ_pos.ne', ?_⟩
  have hlog_ne : Real.log u ≠ 0 := hlog_pos.ne'
  push_cast [P, Q]
  field_simp [hlog_ne]
  ring
