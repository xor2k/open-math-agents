import OMAStatements.S_mo_509427
open OMA.S_mo_509427
open Set Filter MeasureTheory Polynomial
open scoped Topology Interval Real

namespace MO509427

variable {U : Set ℂ}

@[simp] lemma ez (f : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) :
    extendZero U f z = f ⟨z, hz⟩ := by
  classical
  simp [extendZero, hz]

structure Flat (U : Set ℂ) (a b : ℂ) where
  fn : ℝ → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) fn
  mem : ∀ t, fn t ∈ U
  flat : ∃ δ : ℝ, 0 < δ ∧ (∀ t < δ, fn t = a) ∧ (∀ t > 1 - δ, fn t = b)

variable {a b c : ℂ}

def Flat.id (ha : a ∈ U) : Flat U a a :=
  ⟨fun _ => a, contDiff_const, fun _ => ha, 1, by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩

def Flat.rev (p : Flat U a b) : Flat U b a where
  fn t := p.fn (1 - t)
  smooth := p.smooth.comp (contDiff_const.sub contDiff_id)
  mem t := p.mem _
  flat := by
    obtain ⟨δ, hδ, h₀, h₁⟩ := p.flat
    exact ⟨δ, hδ, fun t ht => h₁ _ (by linarith), fun t ht => h₀ _ (by linarith)⟩

noncomputable def Flat.join (p : Flat U a b) (q : Flat U b c) : Flat U a c where
  fn t := if t < 1 / 2 then p.fn (2 * t) else q.fn (2 * t - 1)
  smooth := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have l : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 2 * t) := by fun_prop
    have r : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 2 * t - 1) := by fun_prop
    by_cases h : x < 1 / 2
    · refine (p.smooth.comp l).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with t ht
      rw [if_pos ht]
      rfl
    by_cases h' : 1 / 2 < x
    · refine (q.smooth.comp r).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h'] with t ht
      rw [if_neg (not_lt.mpr ht.le)]
      rfl
    have hx : x = 1 / 2 := by linarith
    subst x
    obtain ⟨d, hd, _, hp⟩ := p.flat
    obtain ⟨e, he, hq, _⟩ := q.flat
    refine (contDiff_const (c := b)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show (1 / 2 : ℝ) < (1 + e) / 2 by linarith),
      lt_mem_nhds (show (1 - d) / 2 < (1 / 2 : ℝ) by linarith)] with t ht ht'
    split
    · exact hp _ (by linarith [show (1 - d) / 2 < t from ht'])
    · exact hq _ (by linarith [show t < (1 + e) / 2 from ht])
  mem t := by split <;> first | apply p.mem | apply q.mem
  flat := by
    obtain ⟨d, hd, hp, _⟩ := p.flat
    obtain ⟨e, he, _, hq⟩ := q.flat
    let δ := min (1 / 4) (min (d / 2) (e / 2))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    have h₀ : δ ≤ 1 / 4 := min_le_left _ _
    have h₁ : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : δ ≤ e / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro t ht
      rw [if_pos (show t < 1 / 2 by linarith)]
      exact hp _ (by linarith)
    · intro t ht
      rw [if_neg (show ¬ t < 1 / 2 by linarith)]
      exact hq _ (by linarith)

lemma Flat.left (p : Flat U a b) : p.fn 0 = a := by
  obtain ⟨δ, hδ, h, _⟩ := p.flat
  exact h _ hδ

lemma Flat.right (p : Flat U a b) : p.fn 1 = b := by
  obtain ⟨δ, hδ, _, h⟩ := p.flat
  exact h _ (by linarith)

noncomputable def Flat.seg {r : ℝ} {x y : ℂ} (h : Metric.ball x r ⊆ U) (hy : y ∈ Metric.ball x r) : Flat U x y where
  fn t := x + Real.smoothTransition (2 * t - 1 / 2) • (y - x)
  smooth := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const)
  mem t := by
    apply h
    let s := Real.smoothTransition (2 * t - 1 / 2)
    have hs : 0 ≤ s := Real.smoothTransition.nonneg _
    have hs' : s ≤ 1 := Real.smoothTransition.le_one _
    rw [Metric.mem_ball] at hy ⊢
    rw [dist_eq_norm] at hy ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt hy
  flat := by
    refine ⟨1 / 4, by norm_num, ?_, ?_⟩
    · intro t ht
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
    · intro t ht
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

end MO509427

namespace MO509427

variable {U : Set ℂ}

lemma cont_ez (_hU : IsOpen U) (f : C(U, ℂ)) : ContinuousOn (extendZero U f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  exact ez f z.property

lemma path_cont (hU : IsOpen U) (f : C(U, ℂ)) {g : ℝ → ℂ}
    (hg : Continuous g) (hm : ∀ t, g t ∈ U) :
    Continuous (fun t => extendZero U f (g t)) :=
  continuousOn_univ.mp ((cont_ez hU f).comp hg.continuousOn (fun t _ => hm t))

lemma parts (hU : IsOpen U) {F f : C(U, ℂ)}
    (hF : ∀ z : U, HasDerivAt (extendZero U F) (f z) z.val)
    (p : ℂ[X]) {g : ℝ → ℂ} (hg : IsSmoothClosedCurve U g) :
    contourIntegral U p f g = -contourIntegral U p.derivative F g := by
  have hd := hg.1.continuous_deriv (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
  have hc := hg.1.continuous
  have h₁ : Continuous (fun t => p.eval (g t) * extendZero U f (g t) * deriv g t) :=
    ((p.continuous.comp hc).mul (path_cont hU f hc hg.2.2)).mul hd
  have h₂ : Continuous (fun t => p.derivative.eval (g t) * extendZero U F (g t) * deriv g t) :=
    ((p.derivative.continuous.comp hc).mul (path_cont hU F hc hg.2.2)).mul hd
  have H (t : ℝ) : HasDerivAt (fun t => p.eval (g t) * extendZero U F (g t))
      (p.eval (g t) * extendZero U f (g t) * deriv g t +
        p.derivative.eval (g t) * extendZero U F (g t) * deriv g t) t := by
    have hg' := (hg.1.differentiable (by simp) t).hasDerivAt
    have hp := (p.hasDerivAt (g t)).comp t hg'
    have hF' := (hF ⟨g t, hg.2.2 t⟩).comp t hg'
    have hh := hp.mul hF'
    change HasDerivAt (fun t => p.eval (g t) * extendZero U F (g t))
      ((p.derivative.eval (g t) * deriv g t) * extendZero U F (g t) +
        p.eval (g t) * (f ⟨g t, hg.2.2 t⟩ * deriv g t)) t at hh
    rw [← ez f (hg.2.2 t)] at hh
    rw [show p.eval (g t) * extendZero U f (g t) * deriv g t +
        p.derivative.eval (g t) * extendZero U F (g t) * deriv g t =
      (p.derivative.eval (g t) * deriv g t) * extendZero U F (g t) +
        p.eval (g t) * (extendZero U f (g t) * deriv g t) by ring]
    exact hh
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
    ((h₁.add h₂).intervalIntegrable 0 1)
  have he : g 1 = g 0 := by simpa using hg.2.1 0
  rw [he, sub_self, intervalIntegral.integral_add (h₁.intervalIntegrable 0 1)
    (h₂.intervalIntegrable 0 1)] at hi
  unfold contourIntegral
  exact eq_neg_of_add_eq_zero_left hi

lemma degree_succ_bound (p : ℂ[X]) (n : ℕ) :
    p.degree < ((n + 1 : ℕ) : WithBot ℕ) ↔ p.degree ≤ (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [degree_eq_natDegree hp]
  change ((p.natDegree : ℕ) : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) ↔ _
  exact WithBot.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithBot.coe_le_coe.symm)

lemma polynomial_primitive (p : ℂ[X]) (n : ℕ) (hp : p.degree < (n : WithBot ℕ)) :
    ∃ q : ℂ[X], q.derivative = p ∧ q.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  let q : ℂ[X] := ∑ i ∈ Finset.range n, monomial (i + 1) (p.coeff i / ((i : ℂ) + 1))
  refine ⟨q, ?_, (degree_succ_bound q n).2 ?_⟩
  · ext i
    rw [coeff_derivative]
    have hne : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
    simp only [q, finsetSum_coeff, coeff_monomial, Nat.add_right_cancel_iff]
    rw [Finset.sum_eq_single i]
    · simp [hne]
    · intro j _ hj
      simp [hj]
    · intro hi
      have hh : n ≤ i := by simpa using hi
      simp [coeff_eq_zero_of_degree_lt (hp.trans_le (WithBot.coe_le_coe.mpr hh))]
  · rw [degree_le_iff_coeff_zero]
    intro i hi
    have hni : n < i := WithBot.coe_lt_coe.mp hi
    simp only [q, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_monomial, if_neg (by omega)]

lemma derivative_holo (hU : IsOpen U) {F f : C(U, ℂ)}
    (hF : IsHolomorphic U F)
    (hf : ∀ z : U, deriv (extendZero U F) z.val = f z) : IsHolomorphic U f := by
  apply (hF.deriv hU).congr
  intro z hz
  rw [ez f hz, hf ⟨z, hz⟩]

lemma holo_closed (hU : IsOpen U) : IsClosed {f : C(U, ℂ) | IsHolomorphic U f} := by
  rw [isClosed_iff_clusterPt]
  intro f hf
  let S : Set C(U, ℂ) := {g | IsHolomorphic U g}
  let l := 𝓝 f ⊓ 𝓟 S
  letI : l.NeBot := hf
  have ht : Tendsto (fun g : C(U, ℂ) => g) l (𝓝 f) := inf_le_left
  have hh : TendstoLocallyUniformlyOn (extendZero U) (extendZero U f) l U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hK hcompact
    let j : K → U := fun z => ⟨z, hK z.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hcompact' : IsCompact (range j) := by
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
      exact isCompact_range hj
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht _ hcompact'
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with g hg z hz
    simpa [j, ez _ (hK hz)] using hg (j ⟨z, hz⟩) (mem_range_self (⟨z, hz⟩ : K))
  exact hh.differentiableOn (show ∀ᶠ g in l, IsHolomorphic U g from
    mem_of_superset (show S ∈ l from (inf_le_right : l ≤ 𝓟 S) (mem_principal_self S)) (fun _ hg => hg)) hU

lemma contour_continuous (hU : IsOpen U) (p : ℂ[X]) {g : ℝ → ℂ}
    (hg : IsSmoothClosedCurve U g) : Continuous (fun f : C(U, ℂ) => contourIntegral U p f g) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let j : ℝ → U := fun t => ⟨g t, hg.2.2 t⟩
  have hj : Continuous j := hg.1.continuous.subtype_mk _
  have hd := hg.1.continuous_deriv (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
  have H : Continuous (fun x : C(U, ℂ) × ℝ =>
      p.eval (g x.2) * x.1 (j x.2) * deriv g x.2) :=
    (((p.continuous.comp hg.1.continuous).comp continuous_snd).mul
      (continuous_eval.comp (continuous_fst.prodMk (hj.comp continuous_snd)))).mul
      (hd.comp continuous_snd)
  simpa [contourIntegral, ez _ (hg.2.2 _), j] using
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) (μ := volume) H (continuous_const (y := (1 : ℝ))))

end MO509427

namespace MO509427

variable {U : Set ℂ} {a b c : ℂ}

noncomputable def Flat.loop (p : Flat U a a) (t : ℝ) : ℂ := p.fn (Int.fract t)

lemma Flat.loop_eq (p : Flat U a a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    p.loop =ᶠ[𝓝 x] p.fn := by
  obtain ⟨d, hd, hl, hr⟩ := p.flat
  have H (t : ℝ) (i : ℤ) (h : (i : ℝ) ≤ t ∧ t < (i : ℝ) + 1) :
      Int.fract t = t - i := by
    change t - (⌊t⌋ : ℝ) = _
    rw [Int.floor_eq_iff.mpr h]
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    filter_upwards [Ioo_mem_nhds (show max (-1) (-d) < (0 : ℝ) by exact max_lt (by norm_num) (by linarith))
      (show (0 : ℝ) < min 1 d by exact lt_min (by norm_num) hd)] with t ht
    have h₁ := (max_lt_iff.mp ht.1)
    have h₂ := (lt_min_iff.mp ht.2)
    by_cases h : 0 ≤ t
    · simp [Flat.loop, Int.fract_eq_self.mpr ⟨h, h₂.1⟩]
    · rw [Flat.loop, H t (-1) (by constructor <;> norm_num <;> linarith), hr, hl t h₂.2]
      norm_num
      linarith [h₁.2]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst x
    filter_upwards [Ioo_mem_nhds (show max 0 (1-d) < (1 : ℝ) by exact max_lt (by norm_num) (by linarith))
      (show (1 : ℝ) < min 2 (1+d) by exact lt_min (by norm_num) (by linarith))] with t ht
    have h₁ := max_lt_iff.mp ht.1
    have h₂ := lt_min_iff.mp ht.2
    by_cases h : t < 1
    · simp [Flat.loop, Int.fract_eq_self.mpr ⟨h₁.1.le, h⟩]
    · rw [Flat.loop, H t 1 (by constructor <;> norm_num <;> linarith), hl, hr t h₁.2]
      norm_num
      linarith [h₂.2]
  filter_upwards [Ioo_mem_nhds h h'] with t ht
  simp [Flat.loop, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]

lemma Flat.loop_curve (p : Flat U a a) : IsSmoothClosedCurve U p.loop := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun t => by simp [Flat.loop, Int.fract_add_one],
    fun t => p.mem _⟩
  intro t
  let k := (⌊t⌋ : ℝ)
  let s := t - k
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h := p.smooth.contDiffAt.congr_of_eventuallyEq (p.loop_eq hs)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => u - k) t :=
    (contDiff_id.sub contDiff_const).contDiffAt
  refine (h.comp t hc).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  change p.fn (Int.fract u) = p.fn (Int.fract (u - k))
  rw [show u = (u - k) + k by ring, show (u - k) + k - k = u - k by ring]
  exact congrArg p.fn (Int.fract_add_intCast (u - k) ⌊t⌋)

noncomputable def integrand (f : C(U, ℂ)) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  extendZero U f (g t) * deriv g t

noncomputable def Flat.val (f : C(U, ℂ)) (p : Flat U a b) : ℂ :=
  ∫ t in (0 : ℝ)..1, integrand f p.fn t

lemma Flat.val_closed (f : C(U, ℂ)) (p : Flat U a a)
    (h : ∀ g, IsSmoothClosedCurve U g → contourIntegral U 1 f g = 0) : p.val f = 0 := by
  rw [Flat.val, ← h _ p.loop_curve, contourIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hh := p.loop_eq ht
  simp [integrand, hh.eq_of_nhds, hh.deriv_eq]

lemma int_affine (f : C(U, ℂ)) {g : ℝ → ℂ}
    (hg : Differentiable ℝ g) {d k l r : ℝ} (hk : k ≠ 0) :
    (∫ t in l..r, integrand f (fun t => g (d + k * t)) t) =
      ∫ t in (d + k*l)..(d + k*r), integrand f g t := by
  have H (t : ℝ) : deriv (fun t => g (d + k * t)) t = k • deriv g (d + k*t) := by
    have h : HasDerivAt (fun t : ℝ => d + k*t) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add d
    exact ((hg _).hasDerivAt.scomp t h).deriv
  simp only [integrand, H, Complex.real_smul]
  simp_rw [show ∀ t : ℝ, extendZero U f (g (d + k*t)) * (↑k * deriv g (d + k*t)) =
    (↑k : ℂ) * (extendZero U f (g (d + k*t)) * deriv g (d + k*t)) from fun t => by ring]
  rw [intervalIntegral.integral_const_mul]
  change (k : ℂ) * (∫ t in l..r, integrand f g (d+k*t)) = _
  rw [intervalIntegral.integral_comp_add_mul (integrand f g) hk d, Complex.real_smul]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  rfl

lemma Flat.val_rev (f : C(U, ℂ)) (p : Flat U a b) : p.rev.val f = -p.val f := by
  unfold Flat.val
  simp only [Flat.rev]
  simp_rw [show ∀ t : ℝ, 1 - t = 1 + (-1) * t from fun t => by ring]
  rw [int_affine f (p.smooth.differentiable (by simp)) (by norm_num)]
  norm_num only [neg_mul, one_mul, mul_zero, neg_zero, add_zero, add_neg_cancel]
  exact intervalIntegral.integral_symm (f := integrand f p.fn) 0 1

lemma Flat.join_left_eq (p : Flat U a b) (q : Flat U b c) {t : ℝ} (ht : t ≤ 1 / 2) :
    (p.join q).fn =ᶠ[𝓝 t] (fun u => p.fn (2*u)) := by
  rcases lt_or_eq_of_le ht with h | rfl
  · filter_upwards [gt_mem_nhds h] with u hu
    change (if u < 1 / 2 then _ else _) = _
    rw [if_pos hu]
  obtain ⟨d, hd, _, hp⟩ := p.flat
  obtain ⟨e, he, hq, _⟩ := q.flat
  filter_upwards [Ioo_mem_nhds (show (1-d)/2 < (1/2 : ℝ) by linarith)
    (show (1/2 : ℝ) < (1+e)/2 by linarith)] with u hu
  simp only [Flat.join]
  split
  · rfl
  · rw [hp _ (by linarith [hu.1]), hq _ (by linarith [hu.2])]

lemma Flat.join_right_eq (p : Flat U a b) (q : Flat U b c) {t : ℝ} (ht : 1 / 2 ≤ t) :
    (p.join q).fn =ᶠ[𝓝 t] (fun u => q.fn (-1 + 2*u)) := by
  rcases lt_or_eq_of_le ht with h | h
  · filter_upwards [lt_mem_nhds h] with u hu
    simp only [Flat.join, if_neg (not_lt.mpr hu.le)]
    congr 1
    ring
  subst t
  obtain ⟨d, hd, _, hp⟩ := p.flat
  obtain ⟨e, he, hq, _⟩ := q.flat
  filter_upwards [Ioo_mem_nhds (show (1-d)/2 < (1/2 : ℝ) by linarith)
    (show (1/2 : ℝ) < (1+e)/2 by linarith)] with u hu
  simp only [Flat.join]
  split
  · rw [hp _ (by linarith [hu.1]), hq _ (by linarith [hu.2])]
  · congr 1
    ring

lemma Flat.val_join (hU : IsOpen U) (f : C(U, ℂ)) (p : Flat U a b) (q : Flat U b c) :
    (p.join q).val f = p.val f + q.val f := by
  let j := p.join q
  have hj : Continuous (integrand f j.fn) :=
    (path_cont hU f j.smooth.continuous j.mem).mul (j.smooth.continuous_deriv (by simp))
  have hl : (∫ t in (0 : ℝ)..(1/2 : ℝ), integrand f j.fn t) = p.val f := by
    calc
      _ = ∫ t in (0 : ℝ)..(1/2 : ℝ), integrand f (fun u => p.fn (0 + 2*u)) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        have h := p.join_left_eq q ht.2
        simp [j, integrand, h.eq_of_nhds, h.deriv_eq]
      _ = _ := by
        rw [int_affine f (p.smooth.differentiable (by simp)) (by norm_num)]
        norm_num [Flat.val]
  have hr : (∫ t in (1/2 : ℝ)..(1 : ℝ), integrand f j.fn t) = q.val f := by
    calc
      _ = ∫ t in (1/2 : ℝ)..(1 : ℝ), integrand f (fun u => q.fn (-1 + 2*u)) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        have h := p.join_right_eq q ht.1
        simp [j, integrand, h.eq_of_nhds, h.deriv_eq]
      _ = _ := by
        rw [int_affine f (q.smooth.differentiable (by simp)) (by norm_num)]
        norm_num [Flat.val]
  rw [← hl, ← hr]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hj.intervalIntegrable _ _) (hj.intervalIntegrable _ _)).symm

end MO509427

namespace MO509427

variable {U : Set ℂ}

lemma Flat.val_unique (hU : IsOpen U) (f : C(U, ℂ))
    (h : ∀ g, IsSmoothClosedCurve U g → contourIntegral U 1 f g = 0)
    {a b c : ℂ} (p : Flat U a c) (q : Flat U b c) (hab : a = b) : p.val f = q.val f := by
  subst b
  have H := (p.join q.rev).val_closed f h
  rw [Flat.val_join hU, Flat.val_rev] at H
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using H)

lemma primitive (hU : IsOpen U) (f : C(U, ℂ))
    (h : ∀ g, IsSmoothClosedCurve U g → contourIntegral U 1 f g = 0) :
    ∃ F : C(U, ℂ), ∀ z : U, HasDerivAt (extendZero U F) (f z) z.val := by
  classical
  let S : Setoid U :=
    ⟨fun x y => Nonempty (Flat U x.val y.val),
      fun x => ⟨Flat.id x.property⟩,
      fun ⟨p⟩ => ⟨p.rev⟩,
      fun ⟨p⟩ ⟨q⟩ => ⟨p.join q⟩⟩
  let Q : U → Quotient S := Quotient.mk S
  let base : U → U := fun z => (Q z).out
  have hasPath (z : U) : Nonempty (Flat U (base z).val z.val) :=
    @Quotient.exact _ S _ _ (Quotient.out_eq (Q z))
  let P (z : U) : Flat U (base z).val z.val := Classical.choice (hasPath z)
  let A (z : U) : ℂ := (P z).val f
  have diff (x y : U) (p : Flat U x.val y.val) : A y - A x = p.val f := by
    have H : Q x = Q y := @Quotient.sound _ S x y ⟨p⟩
    have Hb : (base x).val = (base y).val := congrArg (fun q : Quotient S => q.out.val) H
    have Hval := Flat.val_unique hU f h ((P x).join p) (P y) Hb
    rw [Flat.val_join hU] at Hval
    change A x + p.val f = A y at Hval
    rw [← Hval, add_sub_cancel_left]
  let E (z : ℂ) : ℂ := if hz : z ∈ U then A ⟨z, hz⟩ else 0
  have e_eq (z : U) : E z.val = A z := dif_pos z.property
  have ed (x : U) : HasDerivAt E (f x) x.val := by
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hU x.val x.property
    let B := Metric.ball x.val r
    let s (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)
    have hs : ContDiff ℝ (⊤ : ℕ∞) s := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hsd := hs.continuous_deriv (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
    let w (y : ℂ) (t : ℝ) := x.val + s t • (y - x.val)
    let G (y : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, extendZero U f (w y t) * ((deriv s t : ℝ) : ℂ)
    have Hmem (y : B) (t : ℝ) : w y.val t ∈ U :=
      (Flat.seg hB y.property).mem t
    let j (p : B × ℝ) : U := ⟨w p.1.val p.2, Hmem p.1 p.2⟩
    have hj : Continuous j := by
      apply Continuous.subtype_mk
      dsimp [w]
      exact continuous_const.add ((hs.continuous.comp continuous_snd).smul
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
    have hg : ContinuousAt G x.val := by
      apply ContinuousOn.continuousAt _ (Metric.ball_mem_nhds _ hr)
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun p : B × ℝ => f (j p) * ((deriv s p.2 : ℝ) : ℂ)) :=
        (f.continuous.comp hj).mul (Complex.continuous_ofReal.comp (hsd.comp continuous_snd))
      convert intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := 0) (μ := volume)
        (f := fun (y : B) (t : ℝ) => f (j (y, t)) * ((deriv s t : ℝ) : ℂ)) hc (continuous_const (y := (1 : ℝ))) using 1
      funext y
      apply intervalIntegral.integral_congr
      intro t _
      simp [G, Set.domRestrict, j, ez f (Hmem y t)]
    have hgx : G x.val = f x := by
      have h' (t : ℝ) : HasDerivAt (fun t => (s t : ℂ) * f x)
          (((deriv s t : ℝ) : ℂ) * f x) t := by
        have hreal := (hs.differentiable (by simp) t).hasDerivAt
        simpa [Complex.real_smul, Function.comp_apply] using
          (Complex.ofRealCLM.hasDerivAt.scomp t hreal).mul_const (f x)
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h' t)
        (((Complex.continuous_ofReal.comp hsd).mul continuous_const).intervalIntegrable 0 1)
      have s0 : s 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have s1 : s 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simpa [G, w, ez f x.property, mul_comm (f x), s0, s1] using hi
    rw [hasDerivAt_iff_tendsto_slope, ← hgx]
    apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x.val hr),
      self_mem_nhdsWithin] with y hy hne
    let z : U := ⟨y, hB hy⟩
    let p : Flat U x.val y := Flat.seg hB hy
    have hd (t : ℝ) : deriv p.fn t = deriv s t • (y - x.val) :=
      (((hs.differentiable (by simp) t).hasDerivAt.smul_const (y-x.val)).const_add x.val).deriv
    have hv : p.val f = G y * (y - x.val) := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t _
      change extendZero U f (w y t) * deriv p.fn t = _
      rw [hd, Complex.real_smul]
      exact (mul_assoc _ _ _).symm
    have hn : y - x.val ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_field, e_eq x, show E y = A z from e_eq z, diff x z p, hv, mul_div_cancel_right₀ _ hn]
  have hc : Continuous A := by
    have H : ContinuousOn E U := fun z hz => (ed ⟨z, hz⟩).continuousAt.continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict] at H
    convert H using 1
    funext z
    exact (e_eq z).symm
  let F : C(U, ℂ) := ⟨A, hc⟩
  refine ⟨F, fun z => ?_⟩
  apply (ed z).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds z.property] with y hy
  exact (ez F hy).trans (e_eq ⟨y, hy⟩).symm

end MO509427

namespace MO509427

variable {U : Set ℂ}

def Moments (U : Set ℂ) (n : ℕ) : Set C(U, ℂ) :=
  {f | IsHolomorphic U f ∧ ∀ (p : ℂ[X]), p.degree < (n : WithBot ℕ) →
    ∀ g, IsSmoothClosedCurve U g → contourIntegral U p f g = 0}

lemma characterization (hU : IsOpen U) (n : ℕ) : L U n = Moments U n := by
  induction n with
  | zero =>
    ext f
    change IsHolomorphic U f ↔ IsHolomorphic U f ∧ _
    refine ⟨fun hf => ⟨hf, ?_⟩, And.left⟩
    intro p hp g hg
    have hz : p = 0 := by
      ext i
      simpa using (degree_lt_iff_coeff_zero p 0).mp hp i (Nat.zero_le i)
    simp [hz, contourIntegral]
  | succ n ih =>
    ext f
    change (∃ F ∈ L U n, ∀ z : U, deriv (extendZero U F) z.val = f z) ↔
      f ∈ Moments U (n+1)
    rw [ih]
    constructor
    · rintro ⟨F, ⟨hF, hM⟩, h⟩
      have hd (z : U) : HasDerivAt (extendZero U F) (f z) z.val := by
        rw [← h z]
        exact ((hF z.val z.property).differentiableAt (hU.mem_nhds z.property)).hasDerivAt
      refine ⟨derivative_holo hU hF h, fun p hp g hg => ?_⟩
      rw [parts hU hd p hg, hM _ _ _ hg, neg_zero]
      rw [degree_lt_iff_coeff_zero] at hp ⊢
      intro i hi
      rw [coeff_derivative, hp _ (by omega), zero_mul]
    · rintro ⟨hf, hm⟩
      have H : ∀ g, IsSmoothClosedCurve U g → contourIntegral U 1 f g = 0 := by
        apply hm 1
        rw [degree_one]
        change ((0 : ℕ) : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ)
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n)
      obtain ⟨F, hF⟩ := primitive hU f H
      refine ⟨F, ⟨fun z hz => (hF ⟨z, hz⟩).differentiableAt.differentiableWithinAt, ?_⟩,
        fun z => (hF z).deriv⟩
      intro p hp g hg
      obtain ⟨q, hq, hdeg⟩ := polynomial_primitive p n hp
      have hi := parts hU hF q hg
      rw [hm q hdeg g hg, hq] at hi
      exact neg_eq_zero.mp hi.symm

lemma moments_closed (hU : IsOpen U) (n : ℕ) : IsClosed (Moments U n) := by
  let Z (p : ℂ[X]) (g : ℝ → ℂ) := {f : C(U, ℂ) | contourIntegral U p f g = 0}
  have H : Moments U n = {f | IsHolomorphic U f} ∩
      ⋂ (p : ℂ[X]) (_ : p.degree < (n : WithBot ℕ)) (g : ℝ → ℂ)
        (_ : IsSmoothClosedCurve U g), Z p g := by
    ext f
    simp [Moments, Z]
  rw [H]
  exact (holo_closed hU).inter (isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_iInter fun g => isClosed_iInter fun hg =>
      isClosed_singleton.preimage (contour_continuous hU p hg))

end MO509427

open MO509427

theorem OMA.solution : type_of% @OMA.S_mo_509427.main := by
  intro U hU
  have HC (n : ℕ) : IsClosed (L U n) := by
    rw [characterization hU n]
    exact moments_closed hU n
  refine ⟨fun n => characterization hU n, ?_, HC, isClosed_iInter HC⟩
  ext f
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨h 0, fun p g hg => ?_⟩
    have hp : p.degree < ((p.natDegree + 1 : ℕ) : WithBot ℕ) :=
      (degree_succ_bound p p.natDegree).2 degree_le_natDegree
    have H := h (p.natDegree + 1)
    rw [characterization hU] at H
    exact H.2 p hp g hg
  · rintro ⟨hf, hm⟩ n
    rw [characterization hU]
    exact ⟨hf, fun p _ g hg => hm p g hg⟩
