import OMAStatements.S_mo_239121
import Mathlib



namespace H239121

abbrev X := WithBot ℤ

lemma iic_open (k : ℤ) : IsOpen (Set.Iic ((k : ℤ) : X)) := by
  have : Set.Iic ((k : ℤ) : X) = Set.Iio ((k + 1 : ℤ) : X) := by
    ext x; induction x using WithBot.recBotCoe with
    | bot => simp
    | coe m => simp only [Set.mem_Iic, Set.mem_Iio, WithBot.coe_le_coe, WithBot.coe_lt_coe]; omega
  rw [this]; exact isOpen_Iio

lemma iic_compact (k : ℤ) : IsCompact (Set.Iic ((k : ℤ) : X)) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

instance : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    induction x using WithBot.recBotCoe with
    | bot => exact ⟨_, iic_compact 0, (iic_open 0).mem_nhds (by simp)⟩
    | coe m => exact ⟨_, iic_compact m, (iic_open m).mem_nhds (by simp)⟩

example : LocallyCompactSpace X := inferInstance

instance act : MulAction (Multiplicative ℤ) X where
  smul h x := WithBot.map (fun m => m + Multiplicative.toAdd h) x
  one_smul x := by
    show WithBot.map _ x = x
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe m => rw [WithBot.map_coe]; simp
  mul_smul a b x := by
    show WithBot.map _ x = WithBot.map _ (WithBot.map _ x)
    induction x using WithBot.recBotCoe with
    | bot => simp
    | coe m =>
      rw [WithBot.map_coe, WithBot.map_coe, WithBot.map_coe, WithBot.coe_inj, toAdd_mul]; ring

lemma smul_bot (h : Multiplicative ℤ) : h • (⊥ : X) = ⊥ := rfl
lemma smul_coe (h : Multiplicative ℤ) (m : ℤ) : h • ((m : ℤ) : X) = ((m + Multiplicative.toAdd h : ℤ) : X) := rfl

lemma smul_mono (h : Multiplicative ℤ) : StrictMono (fun x : X => h • x) := by
  intro x y hxy
  induction x using WithBot.recBotCoe with
  | bot => induction y using WithBot.recBotCoe with
    | bot => exact absurd hxy (lt_irrefl _)
    | coe n => simp [smul_bot, smul_coe]
  | coe m => induction y using WithBot.recBotCoe with
    | bot => exact absurd hxy (not_lt_bot)
    | coe n => simp only [smul_coe, WithBot.coe_lt_coe] at hxy ⊢; omega

noncomputable def oiso (h : Multiplicative ℤ) : X ≃o X :=
  StrictMono.orderIsoOfSurjective _ (smul_mono h) (fun y => ⟨h⁻¹ • y, by simp⟩)

instance : ContinuousConstSMul (Multiplicative ℤ) X where
  continuous_const_smul h := (oiso h).continuous

instance : ContinuousSMul (Multiplicative ℤ) X where
  continuous_smul := continuous_prod_of_discrete_left.mpr (fun h => (oiso h).continuous)

noncomputable def χ : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (Units.mk0 (2 : ℂ) two_ne_zero)

lemma χ_apply (h : Multiplicative ℤ) : ((χ h : ℂˣ) : ℂ) = (2 : ℂ) ^ (Multiplicative.toAdd h) := by
  simp [χ]

lemma equiv_zero (φ : LocallyConstant X ℂ)
    (hφ : ∀ (h : Multiplicative ℤ) (x : X), φ (h • x) = (χ h : ℂ) * φ x) : ∀ x, φ x = 0 := by
  have h0 : φ ⊥ = 0 := by
    have := hφ (Multiplicative.ofAdd 1) ⊥
    rw [smul_bot, χ_apply] at this
    simp at this
    linear_combination -this
  have hev : {x | φ x = φ ⊥} ∈ nhds (⊥ : X) := (φ.isLocallyConstant.isOpen_fiber _).mem_nhds rfl
  obtain ⟨l, hl, hsub⟩ := (nhds_bot_basis (α := X)).mem_iff.mp hev
  induction l using WithBot.recBotCoe with
  | bot => exact absurd hl (lt_irrefl _)
  | coe l =>
  intro x
  induction x using WithBot.recBotCoe with
  | bot => exact h0
  | coe m =>
    have h1 := hφ (Multiplicative.ofAdd (l - 1 - m)) (m : X)
    have h2 : φ ((Multiplicative.ofAdd (l - 1 - m)) • (m : X)) = 0 := by
      rw [← h0]; apply hsub
      rw [smul_coe]; simp only [Set.mem_Iio, WithBot.coe_lt_coe, toAdd_ofAdd]; omega
    rw [h2, χ_apply] at h1
    have : (2 : ℂ) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (l - 1 - m))) ≠ 0 := zpow_ne_zero _ two_ne_zero
    exact (mul_eq_zero.mp h1.symm).resolve_left this


lemma summ (v : ℤ → ℂ) (B : ℝ) (N : ℤ) (hB : ∀ m, ‖v m‖ ≤ B) (hN : ∀ m, N < m → v m = 0) :
    Summable (fun m : ℤ => v m * (2 : ℂ) ^ m) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply summable_of_ne_finset_zero (s := Finset.range (N.toNat + 1))
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hN n (by omega), zero_mul]
  · apply Summable.of_norm_bounded (g := fun n : ℕ => B * (1 / 2 : ℝ) ^ n)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
    · intro n
      rw [norm_mul, norm_zpow, Complex.norm_two]
      have : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [this]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

open MeasureTheory

noncomputable instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

noncomputable def μ : Measure X :=
  Measure.sum (fun k : ℕ => ((1 / 2 : ENNReal) ^ k) • Measure.dirac (((Equiv.intEquivNat.symm k : ℤ)) : X))

instance : IsFiniteMeasure μ := by
  constructor
  rw [μ, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric]
  norm_num

lemma bdd (g : LocallyConstant X ℂ) (hg : HasCompactSupport (fun x => g x)) :
    ∃ N : ℤ, ∀ m : ℤ, N < m → g (m : X) = 0 := by
  obtain ⟨b, hb⟩ := hg.isCompact.bddAbove
  induction b using WithBot.recBotCoe with
  | bot =>
    refine ⟨0, fun m _ => ?_⟩
    by_contra hne
    have := hb (subset_tsupport _ hne)
    exact absurd this (by simp)
  | coe N =>
    refine ⟨N, fun m hm => ?_⟩
    by_contra hne
    have := hb (subset_tsupport _ hne)
    rw [WithBot.coe_le_coe] at this; omega

lemma summ_g (g : LocallyConstant X ℂ) (hg : HasCompactSupport (fun x => g x)) :
    Summable (fun m : ℤ => g (m : X) * (2 : ℂ) ^ m) := by
  obtain ⟨N, hN⟩ := bdd g hg
  obtain ⟨B, hB⟩ := g.continuous.bounded_above_of_compact_support hg
  exact summ (fun m => g (m : X)) B N (fun m => hB _) hN

lemma pos (m : ℤ) : μ.real {(m : X)} ≠ 0 := by
  have h1 : μ {(m : X)} ≠ 0 := by
    intro h0
    rw [μ, Measure.sum_apply _ (measurableSet_singleton _), ENNReal.tsum_eq_zero] at h0
    have := h0 (Equiv.intEquivNat m)
    simp at this
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr h1

lemma hyp3 (ψ : LocallyConstant X ℂ)
    (h : ∀ g : LocallyConstant X ℂ, HasCompactSupport (fun x => g x) →
      (∫ x, g x * ψ x ∂μ) = 0) : ψ = 0 := by
  have hint : ∀ m : ℤ, ψ (m : X) = 0 := by
    intro m
    have hc : IsClopen ({(m : X)} : Set X) := ⟨isClosed_singleton, by
      have : ({(m : X)} : Set X) = Set.Ioo ((m - 1 : ℤ) : X) ((m + 1 : ℤ) : X) := by
        ext x; induction x using WithBot.recBotCoe with
        | bot => simp
        | coe n => simp only [Set.mem_singleton_iff, Set.mem_Ioo, WithBot.coe_lt_coe, WithBot.coe_inj]; omega
      rw [this]; exact isOpen_Ioo⟩
    have := h (LocallyConstant.charFn ℂ hc) (by
      apply HasCompactSupport.intro (isCompact_singleton (x := (m : X)))
      intro x hx
      rw [LocallyConstant.coe_charFn]; exact Set.indicator_of_notMem hx _)
    have e : (fun x => (LocallyConstant.charFn ℂ hc) x * ψ x) =
        Set.indicator {(m : X)} (fun _ => ψ (m : X)) := by
      ext x; by_cases hx : x = (m : X) <;> simp [LocallyConstant.charFn, hx]
    rw [e, integral_indicator_const _ (measurableSet_singleton _)] at this
    exact (smul_eq_zero.mp this).resolve_left (pos m)
  have hev : {x | ψ x = ψ ⊥} ∈ nhds (⊥ : X) := (ψ.isLocallyConstant.isOpen_fiber _).mem_nhds rfl
  obtain ⟨l, hl, hsub⟩ := (nhds_bot_basis (α := X)).mem_iff.mp hev
  ext x
  induction x using WithBot.recBotCoe with
  | coe m => exact hint m
  | bot =>
    induction l using WithBot.recBotCoe with
    | bot => exact absurd hl (lt_irrefl _)
    | coe l =>
      have : ψ ((l - 1 : ℤ) : X) = ψ ⊥ := hsub (by simp [WithBot.coe_lt_coe])
      rw [← this, hint]; rfl

end H239121

open H239121 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239121.main) := by
  intro h
  have hU : IsClopen (Set.Iic ((0 : ℤ) : X)) := ⟨isClosed_Iic, iic_open 0⟩
  let f : LocallyConstant X ℂ := LocallyConstant.charFn ℂ hU
  have hfc : HasCompactSupport (fun x => f x) := by
    apply HasCompactSupport.intro (iic_compact 0)
    intro x hx; simp [f, LocallyConstant.charFn, Set.indicator, hx]; exact not_le.mp hx
  have key := h X (Multiplicative ℤ) μ χ continuous_of_discreteTopology
    (fun g ψ hg => (g.continuous.mul ψ.continuous).integrable_of_hasCompactSupport
      (hg.mul_right))
    hyp3
    (fun v _ φ hφ => by simp [equiv_zero φ hφ])
    f hfc (fun φ hφ => by simp [equiv_zero φ hφ])
  have P : ∀ v ∈ OMA.S_mo_239121.twistedSpan (X := X) χ,
      Summable (fun m : ℤ => v (m : X) * (2 : ℂ) ^ m) ∧ ∑' m : ℤ, v (m : X) * (2 : ℂ) ^ m = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨hh, g, hg, rfl⟩ := hv
      set k := Multiplicative.toAdd hh
      have e1 : ∀ m : ℤ, g (hh⁻¹ • (m : X)) * (2 : ℂ) ^ m =
          (fun j : ℤ => g (j : X) * (2 : ℂ) ^ j * (2 : ℂ) ^ k) (Equiv.subRight k m) := by
        intro m
        simp only [Equiv.subRight_apply, smul_coe, toAdd_inv]
        rw [mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_cancel, sub_eq_add_neg]
      have fe : (fun m : ℤ => g (hh⁻¹ • (m : X)) * (2 : ℂ) ^ m) =
          (fun j : ℤ => g (j : X) * (2 : ℂ) ^ j * (2 : ℂ) ^ k) ∘ (Equiv.subRight k) := funext e1
      have S1 : Summable (fun m : ℤ => g (hh⁻¹ • (m : X)) * (2 : ℂ) ^ m) := by
        rw [fe]
        exact (Equiv.summable_iff (Equiv.subRight k)).mpr ((summ_g g hg).mul_right _)
      have T1 : ∑' m : ℤ, g (hh⁻¹ • (m : X)) * (2 : ℂ) ^ m = (∑' j : ℤ, g (j : X) * (2 : ℂ) ^ j) * 2 ^ k := by
        rw [fe, Function.comp_def, Equiv.tsum_eq (Equiv.subRight k) (fun j : ℤ => g (j : X) * (2 : ℂ) ^ j * (2 : ℂ) ^ k),
          tsum_mul_right]
      have S2 := (summ_g g hg).mul_left ((χ hh : ℂ))
      have e2 : (fun m : ℤ => (g (hh⁻¹ • (m : X)) - (χ hh : ℂ) * g (m : X)) * (2 : ℂ) ^ m) =
          fun m : ℤ => g (hh⁻¹ • (m : X)) * (2 : ℂ) ^ m - (χ hh : ℂ) * (g (m : X) * (2 : ℂ) ^ m) := by
        ext m; ring
      refine ⟨?_, ?_⟩
      · rw [e2]; exact S1.sub S2
      · rw [e2, S1.tsum_sub S2, T1, tsum_mul_left, χ_apply]; ring
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · simpa [add_mul] using hx.1.add hy.1
      · simp only [Pi.add_apply, add_mul]; rw [hx.1.tsum_add hy.1, hx.2, hy.2, add_zero]
    | smul a x _ hx =>
      refine ⟨?_, ?_⟩
      · simpa [mul_assoc] using hx.1.mul_left a
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; rw [tsum_mul_left, hx.2, mul_zero]
  obtain ⟨hs, ht⟩ := P _ key
  have hre := Complex.re_tsum hs
  rw [ht] at hre
  have hnn : ∀ m : ℤ, 0 ≤ (f (m : X) * (2 : ℂ) ^ m).re := by
    intro m
    by_cases hm : (m : X) ∈ Set.Iic ((0 : ℤ) : X)
    · simp only [f, LocallyConstant.coe_charFn, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_zpow, Complex.ofReal_re]; positivity
    · have : f (m : X) = 0 := by
        simp only [f, LocallyConstant.coe_charFn]; exact Set.indicator_of_notMem hm _
      rw [this]; simp
  have h0 : (f ((0 : ℤ) : X) * (2 : ℂ) ^ (0 : ℤ)).re = 1 := by
    simp [f, LocallyConstant.coe_charFn]
  have := (Complex.reCLM.summable hs).le_tsum 0 (fun m _ => hnn m)
  simp only [Complex.reCLM_apply] at this
  rw [h0, ← hre] at this
  simp at this
  linarith
