import OMAStatements.S_mo_65867
open OMA.S_mo_65867
open MeasureTheory Set Filter

private lemma mo_pos_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p : Ambient X} (hp : p ∈ probabilities X) (f : C(X, ℝ)) :
    ‖p f‖ ≤ ‖f‖ := by
  have ha := hp.2 (‖f‖ • (1 : C(X, ℝ)) - f) (by
    intro x
    have := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).2
    simpa using sub_nonneg.mpr this)
  have hb := hp.2 (‖f‖ • (1 : C(X, ℝ)) + f) (by
    intro x
    have := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).1
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    linarith)
  change 0 ≤ p (‖f‖ • (1 : C(X, ℝ)) - f) at ha
  change 0 ≤ p (‖f‖ • (1 : C(X, ℝ)) + f) at hb
  rw [map_sub, map_smul, hp.1, smul_eq_mul, mul_one] at ha
  rw [map_add, map_smul, hp.1, smul_eq_mul, mul_one] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma mo_prob_compact (X : Type) [TopologicalSpace X] [CompactSpace X] :
    IsCompact (probabilities X) := by
  have hclosed : IsClosed (probabilities X) := by
    have heq : probabilities X = {p : Ambient X | p (1 : C(X, ℝ)) = 1} ∩
        ⋂ f : C(X, ℝ), ⋂ (_ : ∀ x, 0 ≤ f x), {p : Ambient X | 0 ≤ p f} := by
      ext p
      simp [probabilities]
    rw [heq]
    exact (isClosed_eq (WeakDual.eval_continuous _) continuous_const).inter
      (isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (WeakDual.eval_continuous f))
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset hclosed ?_
  intro p hp
  change WeakDual.toStrongDual p ∈ Metric.closedBall _ _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using mo_pos_bound hp f

private lemma mo_prob_convex (X : Type) [TopologicalSpace X] [CompactSpace X] :
    Convex ℝ (probabilities X) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_⟩
  · change a * p 1 + b * q 1 = 1
    rw [hp.1, hq.1, mul_one, mul_one, hab]
  · intro f hf
    change 0 ≤ a * p f + b * q f
    exact add_nonneg (mul_nonneg ha (hp.2 f hf)) (mul_nonneg hb (hq.2 f hf))

private lemma mo_prob_measure {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {p : Ambient X} (hp : p ∈ probabilities X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = p f := by
  let L : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => p f.toContinuousMap
      map_add' := fun f g => map_add p f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul p a f.toContinuousMap
      monotone' := by
        intro f g h
        have hh := hp.2 (g.toContinuousMap - f.toContinuousMap) (fun x => sub_nonneg.mpr (h x))
        rw [map_sub] at hh
        exact sub_nonneg.mp hh }
  let μ := RealRMK.rieszMeasure L
  have hint (f : C(X, ℝ)) : (∫ x, f x ∂μ) = p f :=
    RealRMK.integral_rieszMeasure L ⟨f, HasCompactSupport.of_compactSpace _⟩
  have h1 := hint 1
  change (∫ _ : X, (1 : ℝ) ∂μ) = p 1 at h1
  rw [integral_const, smul_eq_mul, mul_one, hp.1] at h1
  refine ⟨μ, ⟨?_⟩, RealRMK.regular_rieszMeasure L, hint⟩
  exact (ENNReal.toReal_eq_one_iff _).mp h1

open Filter

private abbrev MoSpace := OnePoint ℕ

local instance : MeasurableSpace MoSpace := borel MoSpace

local instance : BorelSpace MoSpace := ⟨rfl⟩

private noncomputable def moR : C(MoSpace, ℝ) :=
  ⟨fun x => x.elim 0 (fun n => ((n : ℝ) + 1)⁻¹), by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, continuous_of_discreteTopology⟩
    simp only [OnePoint.elim_some, OnePoint.elim_infty]
    have hfilter : coclosedCompact ℕ = atTop := by
      rw [← Nat.cofinite_eq_atTop]
      refine Filter.ext fun s => ?_
      rw [(hasBasis_coclosedCompact (X := ℕ)).mem_iff, Filter.mem_cofinite]
      constructor
      · rintro ⟨t, ⟨_, ht⟩, hts⟩
        exact (isCompact_iff_finite.mp ht).subset (compl_subset_comm.mp hts)
      · intro hs
        exact ⟨sᶜ, ⟨hs.isClosed, hs.isCompact⟩, by simp⟩
    rw [hfilter]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)⟩

private lemma moR_nonneg (x : MoSpace) : 0 ≤ moR x := by
  induction x using OnePoint.rec with
  | infty => exact le_rfl
  | coe n => change 0 ≤ ((n : ℝ) + 1)⁻¹; positivity

private lemma moR_le (x : MoSpace) : moR x ≤ 1 := by
  induction x using OnePoint.rec with
  | infty => exact zero_le_one
  | coe n =>
    change ((n : ℝ) + 1)⁻¹ ≤ 1
    apply (inv_le_one₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def moI (n : ℕ) : C(MoSpace, ℝ) :=
  ⟨({(n : MoSpace)} : Set MoSpace).indicator (fun _ => 1), by
    apply IsClopen.continuous_indicator _ continuous_const
    refine ⟨isClosed_singleton, ?_⟩
    rw [← Set.image_singleton]
    exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)⟩

private lemma moI_integral (μ : Measure MoSpace) (n : ℕ) :
    (∫ x, moI n x ∂μ) = μ.real {(n : MoSpace)} := by
  change (∫ x, ({(n : MoSpace)} : Set MoSpace).indicator (fun _ => (1 : ℝ)) x ∂μ) = _
  rw [integral_indicator (measurableSet_singleton _), integral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]

private noncomputable def moD (x : MoSpace) : Ambient MoSpace :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x)

private lemma moD_apply (x : MoSpace) (f : C(MoSpace, ℝ)) : moD x f = f x := rfl

private lemma moD_prob (x : MoSpace) : moD x ∈ probabilities MoSpace :=
  ⟨ContinuousMap.one_apply x, fun _ hf => hf x⟩

private lemma moD_cont : Continuous moD :=
  WeakDual.continuous_of_continuous_eval fun f => f.continuous

private lemma moI_apply (n : ℕ) (x : MoSpace) [Decidable (x = (n : MoSpace))] :
    moI n x = if x = (n : MoSpace) then 1 else 0 := by
  classical
  by_cases h : x = (n : MoSpace) <;> simp [moI, h]

private lemma mo_prob_ext {p q : Ambient MoSpace}
    (hp : p ∈ probabilities MoSpace) (hq : q ∈ probabilities MoSpace)
    (h : ∀ n, p (moI n) = q (moI n)) : p = q := by
  obtain ⟨μ, hμ, _, hiμ⟩ := mo_prob_measure hp
  obtain ⟨ν, hν, _, hiν⟩ := mo_prob_measure hq
  have := hμ
  have := hν
  have hs (n : ℕ) : μ {(n : MoSpace)} = ν {(n : MoSpace)} := by
    have hh := (hiμ (moI n)).trans ((h n).trans (hiν (moI n)).symm)
    rw [moI_integral, moI_integral] at hh
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh
  have hc : ({OnePoint.infty} : Set MoSpace)ᶜ = ⋃ n : ℕ, {(n : MoSpace)} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe n => simp
  have hdis : Pairwise (fun i j : ℕ => Disjoint ({(i : MoSpace)} : Set MoSpace) {(j : MoSpace)}) := by
    intro i j hij
    simpa using hij
  have hu (ρ : Measure MoSpace) :
      ρ (⋃ n : ℕ, ({(n : MoSpace)} : Set MoSpace)) = ∑' n : ℕ, ρ {(n : MoSpace)} :=
    measure_iUnion hdis (fun _ => measurableSet_singleton _)
  have he : μ = ν := by
    apply Measure.ext_of_singleton
    intro x
    induction x using OnePoint.rec with
    | coe n => exact hs n
    | infty =>
      rw [← compl_compl ({OnePoint.infty} : Set MoSpace),
        measure_compl ((measurableSet_singleton _).compl) (measure_ne_top _ _),
        measure_compl ((measurableSet_singleton _).compl) (measure_ne_top _ _),
        measure_univ, measure_univ, hc, hu, hu]
      simp_rw [hs]
  apply DFunLike.ext
  intro f
  rw [← hiμ, ← hiν, he]

private noncomputable def moMul (p : Ambient MoSpace) (g : C(MoSpace, ℝ)) :
    Ambient MoSpace :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual p).comp
    (LinearMap.mkContinuous
      ({ toFun := fun f => g * f
         map_add' := mul_add g
         map_smul' := fun a f => mul_smul_comm a g f } : C(MoSpace, ℝ) →ₗ[ℝ] C(MoSpace, ℝ)) ‖g‖
      (fun f => norm_mul_le g f)))

private lemma moMul_apply (p : Ambient MoSpace) (g f : C(MoSpace, ℝ)) :
    moMul p g f = p (g * f) := rfl

private lemma mo_prob_test {p : Ambient MoSpace} (hp : p ∈ probabilities MoSpace)
    (n : ℕ) : 0 ≤ p (moI n) ∧ p (moI n) ≤ 1 := by
  constructor
  · exact hp.2 _ (by classical exact fun x => by rw [moI_apply]; split <;> norm_num)
  · have h := hp.2 (1 - moI n) (by
      classical
      intro x
      simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, moI_apply]
      split <;> norm_num)
    rw [map_sub, hp.1] at h
    linarith

private lemma moI_mul (g : C(MoSpace, ℝ)) (n : ℕ) :
    g * moI n = g (n : MoSpace) • moI n := by
  classical
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, moI_apply]
  split_ifs with h
  · rw [h]
  · simp

private lemma mo_extreme : (probabilities MoSpace).extremePoints ℝ = Set.range moD := by
  classical
  ext p
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hp, he⟩
    have h01 (n : ℕ) : p (moI n) = 0 ∨ p (moI n) = 1 := by
      by_contra! h
      let g := moI n
      let a := p g
      let b := p (1 - g)
      have ha : 0 < a := lt_of_le_of_ne (mo_prob_test hp n).1 (Ne.symm h.1)
      have hb₀ : a < 1 := lt_of_le_of_ne (mo_prob_test hp n).2 h.2
      have hb₁ : b = 1 - a := by
        dsimp [a, b]
        rw [map_sub, hp.1]
      have hb : 0 < b := by linarith
      let q := a⁻¹ • moMul p g
      let r := b⁻¹ • moMul p (1 - g)
      have hmem (w : C(MoSpace, ℝ)) (hw : ∀ x, 0 ≤ w x) (hpos : 0 < p w) :
          (p w)⁻¹ • moMul p w ∈ probabilities MoSpace := by
        refine ⟨?_, ?_⟩
        · change (p w)⁻¹ * moMul p w 1 = 1
          rw [moMul_apply, mul_one, inv_mul_cancel₀ hpos.ne']
        · intro f hf
          change 0 ≤ (p w)⁻¹ * moMul p w f
          rw [moMul_apply]
          exact mul_nonneg (inv_nonneg.mpr hpos.le)
            (hp.2 _ fun x => mul_nonneg (hw x) (hf x))
      have hq : q ∈ probabilities MoSpace := hmem g (by
        intro x
        dsimp [g]
        rw [moI_apply]
        split <;> norm_num) ha
      have hr : r ∈ probabilities MoSpace := hmem (1 - g) (by
        intro x
        simp only [g, ContinuousMap.sub_apply, ContinuousMap.one_apply, moI_apply]
        split <;> norm_num) hb
      have hcomb : a • q + b • r = p := by
        apply DFunLike.ext
        intro f
        change a * (a⁻¹ * moMul p g f) + b * (b⁻¹ * moMul p (1 - g) f) = p f
        rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
          ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, moMul_apply, moMul_apply, ← map_add]
        congr 1
        rw [sub_mul, one_mul]
        abel
      have hseg : p ∈ openSegment ℝ q r :=
        ⟨a, b, ha, hb, by linarith, hcomb⟩
      have hqp := (he q hq r hr hseg).1
      have hval : q g = 1 := by
        change a⁻¹ * moMul p g g = 1
        rw [moMul_apply, show g * g = g by
          ext x
          simp only [g, ContinuousMap.mul_apply, moI_apply]
          split <;> norm_num]
        exact inv_mul_cancel₀ ha.ne'
      rw [hqp] at hval
      exact h.2 hval
    by_cases h : ∃ n : ℕ, p (moI n) = 1
    · obtain ⟨n, hn⟩ := h
      refine ⟨(n : MoSpace), (mo_prob_ext hp (moD_prob _) fun m => ?_).symm⟩
      rw [moD_apply, moI_apply]
      by_cases hmn : n = m
      · subst m
        simpa using hn
      · have hz := hp.2 (1 - (moI n + moI m)) (by
          intro x
          simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.add_apply, moI_apply]
          split_ifs with h₁ h₂ h₂
          · exact (hmn (by simpa using h₁.symm.trans h₂)).elim
          all_goals norm_num)
        rw [map_sub, map_add, hp.1, hn] at hz
        have hzero : p (moI m) = 0 := le_antisymm (by linarith) (mo_prob_test hp m).1
        simpa [hmn] using hzero
    · refine ⟨OnePoint.infty, (mo_prob_ext hp (moD_prob _) fun n => ?_).symm⟩
      rw [moD_apply, moI_apply, if_neg (OnePoint.infty_ne_coe n)]
      exact (h01 n).resolve_right (fun hn => h ⟨n, hn⟩)
  · rintro ⟨x, rfl⟩
    refine ⟨moD_prob _, ?_⟩
    intro q hq r hr hs
    obtain ⟨a, b, ha, hb, hab, hs⟩ := hs
    have hv (n : ℕ) : q (moI n) = moD x (moI n) ∧ r (moI n) = moD x (moI n) := by
      have h := congrArg (fun p : Ambient MoSpace => p (moI n)) hs
      change a * q (moI n) + b * r (moI n) = moD x (moI n) at h
      have hq' := mo_prob_test hq n
      have hr' := mo_prob_test hr n
      rw [moD_apply, moI_apply] at h ⊢
      split_ifs at h ⊢ <;> constructor <;> nlinarith
    exact ⟨mo_prob_ext hq (moD_prob _) fun n => (hv n).1,
      mo_prob_ext hr (moD_prob _) fun n => (hv n).2⟩

private noncomputable def moW : C(MoSpace, ℝ) := moR * moR

private lemma moW_apply (x : MoSpace) : moW x = moR x * moR x := rfl

private noncomputable def moT (p : Ambient MoSpace) : Ambient MoSpace :=
  moMul p moW + p (1 - moW) • moD OnePoint.infty

private lemma moT_apply (p : Ambient MoSpace) (f : C(MoSpace, ℝ)) :
    moT p f = p (moW * f) + p (1 - moW) * f OnePoint.infty := rfl

private lemma moT_cont : Continuous moT := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  simp only [moT_apply]
  exact (WeakDual.eval_continuous _).add ((WeakDual.eval_continuous _).mul continuous_const)

private lemma moT_prob {p : Ambient MoSpace} (hp : p ∈ probabilities MoSpace) :
    moT p ∈ probabilities MoSpace := by
  refine ⟨?_, ?_⟩
  · rw [moT_apply, ContinuousMap.one_apply, mul_one, mul_one, map_sub, hp.1]
    ring
  · intro f hf
    rw [moT_apply]
    apply add_nonneg
    · exact hp.2 _ fun x => mul_nonneg (by rw [moW_apply]; exact mul_nonneg (moR_nonneg x) (moR_nonneg x)) (hf x)
    · apply mul_nonneg _ (hf _)
      apply hp.2
      intro x
      simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, moW_apply, sub_nonneg]
      nlinarith [moR_nonneg x, moR_le x]

private lemma moT_combo (p q : Ambient MoSpace) (a b : ℝ) :
    moT (a • p + b • q) = a • moT p + b • moT q := by
  apply DFunLike.ext
  intro f
  change _ = a * moT p f + b * moT q f
  simp only [moT_apply]
  change a * p (moW * f) + b * q (moW * f) +
      (a * p (1 - moW) + b * q (1 - moW)) * f OnePoint.infty = _
  ring

private lemma moT_inj : Set.InjOn moT (probabilities MoSpace) := by
  classical
  intro p hp q hq he
  apply mo_prob_ext hp hq
  intro n
  have hh := congrArg (fun z : Ambient MoSpace => z (moI n)) he
  simp only [moT_apply, moI_mul, map_smul, smul_eq_mul, moI_apply,
    if_neg (OnePoint.infty_ne_coe n), mul_zero, add_zero] at hh
  have hpos : 0 < moW (n : MoSpace) := by
    change 0 < ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹
    positivity
  exact mul_left_cancel₀ hpos.ne' hh

private noncomputable def moS : Set (Ambient MoSpace) :=
  Set.range (fun p : probabilities MoSpace => moT p.val)

private lemma moS_iff (z : Ambient MoSpace) :
    z ∈ moS ↔ ∃ p ∈ probabilities MoSpace, moT p = z := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

private lemma moS_convex : Convex ℝ moS := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p, hp, rfl⟩ := (moS_iff x).mp hx
  obtain ⟨q, hq, rfl⟩ := (moS_iff y).mp hy
  exact (moS_iff _).mpr ⟨_, mo_prob_convex _ hp hq ha hb hab, moT_combo p q a b⟩

private lemma moS_extreme :
    moS.extremePoints ℝ = Set.range (moT ∘ moD) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, he⟩ := mem_extremePoints.mp hz
    obtain ⟨p, hp, rfl⟩ := (moS_iff _).mp hz
    have hpe : p ∈ (probabilities MoSpace).extremePoints ℝ := by
      refine mem_extremePoints.mpr ⟨hp, ?_⟩
      intro q hq r hr hs
      obtain ⟨a, b, ha, hb, hab, hs⟩ := hs
      have hh := he (moT q) ((moS_iff _).mpr ⟨q, hq, rfl⟩)
        (moT r) ((moS_iff _).mpr ⟨r, hr, rfl⟩)
        ⟨a, b, ha, hb, hab, (moT_combo q r a b).symm.trans (congrArg moT hs)⟩
      exact ⟨moT_inj hq hp hh.1, moT_inj hr hp hh.2⟩
    rw [mo_extreme] at hpe
    obtain ⟨x, rfl⟩ := hpe
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    have hp : moD x ∈ probabilities MoSpace := moD_prob x
    have hpe : moD x ∈ (probabilities MoSpace).extremePoints ℝ := by
      rw [mo_extreme]
      exact ⟨x, rfl⟩
    refine mem_extremePoints.mpr ⟨(moS_iff _).mpr ⟨_, hp, rfl⟩, ?_⟩
    intro q hq r hr hs
    obtain ⟨q₀, hq₀, rfl⟩ := (moS_iff _).mp hq
    obtain ⟨r₀, hr₀, rfl⟩ := (moS_iff _).mp hr
    obtain ⟨a, b, ha, hb, hab, hs⟩ := hs
    have hcomb := moT_inj (mo_prob_convex _ hq₀ hr₀ ha.le hb.le hab) hp
      ((moT_combo q₀ r₀ a b).trans hs)
    obtain ⟨hhq, hhr⟩ := (mem_extremePoints.mp hpe).2 q₀ hq₀ r₀ hr₀ ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨congrArg moT hhq, congrArg moT hhr⟩

private lemma moD_inj : Function.Injective moD := by
  classical
  intro x y he
  have hc (n : ℕ) : moI n x = moI n y :=
    congrArg (fun p : Ambient MoSpace => p (moI n)) he
  have h (n : ℕ) : x = (n : MoSpace) ↔ y = (n : MoSpace) := by
    specialize hc n
    simp only [moI_apply] at hc
    split_ifs at hc <;> simp_all
  induction x using OnePoint.rec with
  | coe n => exact ((h n).mp rfl).symm
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe n => exact (h n).mpr rfl

private noncomputable def moE : MoSpace ≃ₜ (moS.extremePoints ℝ) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x => (⟨moT (moD x), by rw [moS_extreme]; exact ⟨x, rfl⟩⟩ : moS.extremePoints ℝ))
      ⟨fun x y h => moD_inj (moT_inj (moD_prob x) (moD_prob y) (congrArg Subtype.val h)),
        fun z => by
          let y : Ambient MoSpace := z.val
          have hz : y ∈ moS.extremePoints ℝ := z.property
          rw [moS_extreme] at hz
          obtain ⟨x, hx⟩ := hz
          exact ⟨x, Subtype.ext hx⟩⟩)
    ((moT_cont.comp moD_cont).subtype_mk (fun x => by rw [moS_extreme]; exact ⟨x, rfl⟩))

private lemma moE_apply (x : MoSpace) : (moE x).val = moT (moD x) := rfl

private lemma mo_int_integrable (μ : Measure MoSpace) [IsFiniteMeasure μ]
    (f : C(MoSpace, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def mo_ofMeasure (μ : Measure MoSpace) [IsProbabilityMeasure μ] :
    Ambient MoSpace :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    ({ toFun := fun f => ∫ x, f x ∂μ
       map_add' := fun f g => integral_add (mo_int_integrable μ f) (mo_int_integrable μ g)
       map_smul' := fun a f => integral_smul a f } : C(MoSpace, ℝ) →ₗ[ℝ] ℝ)
    1 (fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ 1 * ‖f‖
      simpa [Measure.real] using
        (norm_integral_le_of_norm_le_const
          (ae_of_all μ (ContinuousMap.norm_coe_le_norm f)))))

private lemma mo_ofMeasure_apply (μ : Measure MoSpace) [IsProbabilityMeasure μ]
    (f : C(MoSpace, ℝ)) : mo_ofMeasure μ f = ∫ x, f x ∂μ := rfl

private lemma mo_ofMeasure_prob (μ : Measure MoSpace) [IsProbabilityMeasure μ] :
    mo_ofMeasure μ ∈ probabilities MoSpace := by
  refine ⟨?_, fun f hf => integral_nonneg hf⟩
  rw [mo_ofMeasure_apply]
  simp [ContinuousMap.one_apply, integral_const, Measure.real]

private lemma moE_integral (μ : Measure MoSpace) [IsProbabilityMeasure μ]
    (f : C(MoSpace, ℝ)) :
    (∫ x, (moE x).val f ∂μ) = moT (mo_ofMeasure μ) f := by
  simp only [moE_apply, moT_apply, moD_apply, mo_ofMeasure_apply]
  rw [show (fun x => (moW * f) x + (1 - moW) x * f OnePoint.infty) =
      fun x => (moW * f) x + f OnePoint.infty • (1 - moW) x by
        funext x; exact congrArg ((moW * f) x + ·) (mul_comm _ _)]
  calc
    _ = (∫ x, (moW * f) x ∂μ) + (∫ x, f OnePoint.infty • (1 - moW) x ∂μ) :=
      integral_add (mo_int_integrable μ (moW * f))
        ((mo_int_integrable μ (1 - moW)).smul (f OnePoint.infty))
    _ = _ := by rw [integral_smul, smul_eq_mul, mul_comm (f OnePoint.infty)]

private lemma mo_bauer : IsBauer MoSpace moS := by
  refine ⟨⟨_, ⟨⟨moD OnePoint.infty, moD_prob _⟩, rfl⟩⟩, ?_, moS_convex, ?_, ?_⟩
  · have : CompactSpace (probabilities MoSpace) := isCompact_iff_compactSpace.mp (mo_prob_compact MoSpace)
    exact isCompact_range (moT_cont.comp continuous_subtype_val)
  · rw [moS_extreme]
    exact isCompact_range (moT_cont.comp moD_cont)
  · let : MeasurableSpace (moS.extremePoints ℝ) := borel (moS.extremePoints ℝ)
    let : BorelSpace (moS.extremePoints ℝ) := ⟨rfl⟩
    intro z hz
    obtain ⟨p, hp, rfl⟩ := (moS_iff _).mp hz
    obtain ⟨μ, hμ, hreg, hint⟩ := mo_prob_measure hp
    have := hμ
    have := hreg
    have hμp : mo_ofMeasure μ = p := DFunLike.ext _ _ hint
    have hfun (f : C(MoSpace, ℝ)) : Continuous (fun e : moS.extremePoints ℝ => e.val f) :=
      (WeakDual.eval_continuous f).comp continuous_subtype_val
    refine ⟨Measure.map moE μ, ⟨?_, hreg.map moE, ?_⟩, ?_⟩
    · exact Measure.isProbabilityMeasure_map moE.continuous.measurable.aemeasurable
    · intro f
      rw [integral_map moE.continuous.measurable.aemeasurable (hfun f).aestronglyMeasurable,
        moE_integral, hμp]
    · rintro ν ⟨hν, hνreg, hνint⟩
      have := hν
      have := hνreg
      let ρ := Measure.map moE.symm ν
      have : IsProbabilityMeasure ρ :=
        Measure.isProbabilityMeasure_map moE.symm.continuous.measurable.aemeasurable
      have : ρ.Regular := hνreg.map moE.symm
      have hmap : Measure.map moE ρ = ν := by
        dsimp only [ρ]
        rw [Measure.map_map moE.continuous.measurable moE.symm.continuous.measurable]
        simp [Function.comp_def]
      have hρp : mo_ofMeasure ρ = p := by
        apply moT_inj (mo_ofMeasure_prob ρ) hp
        apply DFunLike.ext
        intro f
        rw [← moE_integral, ← integral_map moE.continuous.measurable.aemeasurable
          (hfun f).aestronglyMeasurable, hmap, hνint]
      have heq : ρ = μ := by
        apply Measure.ext_of_integral_eq_on_compactlySupported
        intro f
        exact (congrArg (fun q : Ambient MoSpace => q f.toContinuousMap) (hρp.trans hμp.symm))
      rw [← heq, hmap]

private noncomputable def moH : probabilities MoSpace ≃ₜ moS := by
  letI : CompactSpace (probabilities MoSpace) := isCompact_iff_compactSpace.mp (mo_prob_compact MoSpace)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (fun p : probabilities MoSpace => moT p.val)
      (fun p q h => Subtype.ext (moT_inj p.property q.property h)))
    ((moT_cont.comp continuous_subtype_val).subtype_mk _)

private noncomputable def moF (z : Ambient MoSpace) : ℝ := by
  classical
  exact if h : z ∈ moS then (moH.symm ⟨z, h⟩).val moR else 0

private lemma moF_apply (p : Ambient MoSpace) (hp : p ∈ probabilities MoSpace) :
    moF (moT p) = p moR := by
  have hh : moT p ∈ moS := (moS_iff _).mpr ⟨p, hp, rfl⟩
  rw [moF, dif_pos hh]
  change (moH.symm (moH ⟨p, hp⟩)).val moR = _
  rw [moH.symm_apply_apply]

private lemma moF_cont : ContinuousOn moF moS := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (WeakDual.eval_continuous moR).comp (continuous_subtype_val.comp moH.symm.continuous)
  convert h using 1
  funext x
  change moF x.val = _
  exact dif_pos x.property

private lemma moF_affine : AffineOn MoSpace moS moF := by
  intro z hz y hy a b ha hb hab
  obtain ⟨p, hp, rfl⟩ := (moS_iff _).mp hz
  obtain ⟨q, hq, rfl⟩ := (moS_iff _).mp hy
  rw [← moT_combo, moF_apply _ (mo_prob_convex _ hp hq ha hb hab), moF_apply _ hp, moF_apply _ hq]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65867.main) := by
  intro h
  have hs : moS ⊆ probabilities MoSpace := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := (moS_iff _).mp hz
    exact moT_prob hp
  obtain ⟨f, hf⟩ := h MoSpace moS hs mo_bauer moF moF_cont moF_affine
  have htest (x : MoSpace) : moR x = moT (moD x) f :=
    (moF_apply _ (moD_prob x)).symm.trans (hf _ ((moS_iff _).mpr ⟨_, moD_prob x, rfl⟩))
  have hzero := htest OnePoint.infty
  rw [moT_apply, moD_apply, moD_apply] at hzero
  have hRzero : moR OnePoint.infty = 0 := rfl
  have hzero' : f OnePoint.infty = 0 := by
    simpa [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      moW_apply, hRzero] using hzero.symm
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have hh := htest (n : MoSpace)
  rw [moT_apply, moD_apply, moD_apply, hzero', mul_zero, add_zero] at hh
  simp only [ContinuousMap.mul_apply, moW_apply] at hh
  change ((n : ℝ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹) * f (n : MoSpace) at hh
  have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hnz] at hh
  have hbound := (abs_le.mp (ContinuousMap.norm_coe_le_norm f (n : MoSpace))).2
  nlinarith
