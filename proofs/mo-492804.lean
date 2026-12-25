import OMAStatements.S_mo_492804

namespace OMA.S_mo_492804

open scoped ContDiff
open Topology

lemma cd {n : ℕ} (f : Smooth n) : ContDiff ℝ ∞ f.1 := f.2

section Forward

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : Smooth n →ₐ[ℝ] (H →L[ℂ] H))

/-- The quadratic form of a represented function. -/
noncomputable def qf (f : Smooth n) (v : H) : ℝ := (inner ℂ (φ f v) v).re

lemma inner_self_c (v : H) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma alg_apply (c : ℝ) (v : H) : (algebraMap ℝ (H →L[ℂ] H) c) v = (c : ℂ) • v := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one]
  rfl

lemma qf_add (f g : Smooth n) (v : H) : qf φ (f + g) v = qf φ f v + qf φ g v := by
  simp only [qf, map_add, ContinuousLinearMap.add_apply, inner_add_left, Complex.add_re]

lemma qf_smul (c : ℝ) (f : Smooth n) (v : H) :
    qf φ (algebraMap ℝ (Smooth n) c * f) v = c * qf φ f v := by
  simp only [qf, map_mul, AlgHom.commutes, ContinuousLinearMap.mul_apply, alg_apply,
    inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

lemma qf_const (c : ℝ) (v : H) : qf φ (algebraMap ℝ (Smooth n) c) v = c * ‖v‖ ^ 2 := by
  simp only [qf, AlgHom.commutes, alg_apply, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, inner_self_c, Complex.ofReal_re]

variable (hsa : ∀ f, IsSelfAdjoint (φ f))

include hsa

lemma symm (f : Smooth n) (v w : H) : inner ℂ (φ f v) w = inner ℂ v (φ f w) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hsa f) v w

lemma qf_sq (f : Smooth n) (v : H) : qf φ (f * f) v = ‖φ f v‖ ^ 2 := by
  simp only [qf, map_mul, ContinuousLinearMap.mul_apply]
  rw [symm φ hsa, inner_self_c, Complex.ofReal_re]

lemma qf_conj (f g : Smooth n) (v : H) : qf φ (f * (g * f)) v = qf φ g (φ f v) := by
  simp only [qf, map_mul, ContinuousLinearMap.mul_apply]
  rw [symm φ hsa]

lemma qf_nonneg (f : Smooth n) (hf : ∀ x, 0 ≤ f.1 x) (v : H) : 0 ≤ qf φ f v := by
  have h : ∀ δ : ℝ, 0 < δ → 0 ≤ qf φ f v + δ * ‖v‖ ^ 2 := by
    intro δ hδ
    have hs : ContDiff ℝ ∞ fun x => Real.sqrt (f.1 x + δ) :=
      ContDiff.sqrt ((cd f).add contDiff_const) fun x => (by linarith [hf x] : 0 < f.1 x + δ).ne'
    let s : Smooth n := ⟨_, hs⟩
    have e : s * s = f + algebraMap ℝ (Smooth n) δ := by
      apply Subtype.ext
      funext x
      exact Real.mul_self_sqrt (by linarith [hf x])
    have h1 := qf_sq φ hsa s v
    rw [e, qf_add, qf_const] at h1
    rw [h1]
    positivity
  by_contra hneg
  push Not at hneg
  have hv : 0 < ‖v‖ ^ 2 + 1 := by positivity
  have h2 := h (-(qf φ f v) / (‖v‖ ^ 2 + 1)) (div_pos (by linarith) hv)
  have h3 : -(qf φ f v) / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 < -(qf φ f v) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hv]
    nlinarith
  linarith

lemma qf_mono (f g : Smooth n) (h : ∀ x, f.1 x ≤ g.1 x) (v : H) : qf φ f v ≤ qf φ g v := by
  have h1 := qf_nonneg φ hsa (g - f) (fun x => sub_nonneg.mpr (h x)) v
  have h2 := qf_add φ f (g - f) v
  rw [add_sub_cancel] at h2
  linarith

omit hsa in
/-- The squared radius. -/
noncomputable def rad (n : ℕ) : Smooth n :=
  ⟨fun x => ‖x‖ ^ 2, (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : Space n => ‖x‖ ^ 2)⟩

omit hsa in
lemma qf_rad (v : H) : qf φ (rad n) v ≤ ‖φ (rad n)‖ * ‖v‖ ^ 2 := by
  have h1 : qf φ (rad n) v ≤ ‖inner ℂ (φ (rad n) v) v‖ := Complex.re_le_norm _
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (φ (rad n) v) v
  have h3 := (φ (rad n)).le_opNorm v
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
  calc _ ≤ _ := h1.trans (h2.trans h4)
    _ = _ := by ring

lemma far (h : Smooth n) (hh : ∀ x, ‖x‖ ^ 2 ≤ ‖φ (rad n)‖ + 1 → h.1 x = 0) : φ h = 0 := by
  ext v
  have h1 := qf_mono φ hsa (algebraMap ℝ (Smooth n) (‖φ (rad n)‖ + 1) * (h * h))
    (h * (rad n * h)) (fun x => by
      change (‖φ (rad n)‖ + 1) * (h.1 x * h.1 x) ≤ h.1 x * (‖x‖ ^ 2 * h.1 x)
      by_cases hx : ‖x‖ ^ 2 ≤ ‖φ (rad n)‖ + 1
      · rw [hh x hx]; simp
      · push Not at hx
        have := mul_le_mul_of_nonneg_right hx.le (mul_self_nonneg (h.1 x))
        linarith) v
  rw [qf_smul, qf_sq φ hsa, qf_conj φ hsa] at h1
  have h2 := qf_rad φ (φ h v)
  have h3 : ‖φ h v‖ ^ 2 ≤ 0 := by linarith
  have h4 : ‖φ h v‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
  simpa using h4

omit hsa in
lemma smooth_cont (f : Smooth n) : Continuous f.1 := (cd f).continuous

theorem forward (I : Ideal (Smooth n)) (hI : ∀ f, φ f = 0 ↔ f ∈ I) :
    ∃ K : Set (Space n), IsCompact K ∧ I = vanishing K := by
  set M := ‖φ (rad n)‖ with hM
  let B : Set (Space n) := {x | ‖x‖ ^ 2 ≤ M + 2}
  have hM0 : 0 ≤ M := norm_nonneg _
  have hBc : IsCompact B := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_norm.pow 2) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Space n)) (r := M + 3)).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    have hx' : ‖x‖ ^ 2 ≤ M + 2 := hx
    by_contra h
    push Not at h
    nlinarith [norm_nonneg x]
  let K : Set (Space n) := B ∩ ⋂ f ∈ I, {x | f.1 x = 0}
  have hKc : IsCompact K := hBc.inter_right
    (isClosed_biInter fun f _ => isClosed_eq (smooth_cont f) continuous_const)
  refine ⟨K, hKc, le_antisymm ?_ ?_⟩
  · intro f hf x hx
    have := Set.mem_iInter₂.mp hx.2 f hf
    exact this
  intro f hf
  rw [← hI]
  have claim : ∀ ε : ℝ, 0 < ε → ∃ g ∈ I, (∀ x, 0 ≤ g.1 x) ∧ ∀ x ∈ B, f.1 x ^ 2 ≤ ε + g.1 x := by
    intro ε hε
    refine hBc.induction_on (p := fun s => ∃ g ∈ I, (∀ x, 0 ≤ g.1 x) ∧
      ∀ x ∈ s, f.1 x ^ 2 ≤ ε + g.1 x) ?_ ?_ ?_ ?_
    · exact ⟨0, I.zero_mem, fun _ => le_rfl, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · rintro s t hst ⟨g, hg, h0, h1⟩
      exact ⟨g, hg, h0, fun x hx => h1 x (hst hx)⟩
    · rintro s t ⟨g, hg, h0, h1⟩ ⟨g', hg', h0', h1'⟩
      refine ⟨g + g', I.add_mem hg hg', fun x => add_nonneg (h0 x) (h0' x), fun x hx => ?_⟩
      change _ ≤ ε + (g.1 x + g'.1 x)
      rcases hx with hx | hx
      · linarith [h1 x hx, h0' x]
      · linarith [h1' x hx, h0 x]
    · intro x hxB
      by_cases hxK : ∀ g ∈ I, g.1 x = 0
      · have hfx : f.1 x = 0 := hf x ⟨hxB, Set.mem_iInter₂.mpr hxK⟩
        refine ⟨{y | f.1 y ^ 2 < ε}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt ((smooth_cont f).pow 2) continuous_const).mem_nhds ?_), 0, I.zero_mem,
          fun _ => le_rfl, fun y hy => ?_⟩
        · change f.1 x ^ 2 < ε
          rw [hfx]; simpa using hε
        · change _ ≤ ε + 0
          have : f.1 y ^ 2 < ε := hy
          linarith
      · push Not at hxK
        obtain ⟨g, hg, hgx⟩ := hxK
        let c : ℝ := (f.1 x ^ 2 + 1) / (g.1 x * g.1 x)
        have hc : 0 ≤ c := div_nonneg (by positivity) (mul_self_nonneg _)
        let G : Smooth n := algebraMap ℝ (Smooth n) c * (g * g)
        have hG : ∀ y, G.1 y = c * (g.1 y * g.1 y) := fun y => rfl
        refine ⟨{y | f.1 y ^ 2 < ε + G.1 y}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt ((smooth_cont f).pow 2)
            (continuous_const.add (smooth_cont G))).mem_nhds ?_), G,
          I.mul_mem_left _ (I.mul_mem_left _ hg), fun y => ?_, fun y hy => ?_⟩
        · change f.1 x ^ 2 < ε + G.1 x
          rw [hG, div_mul_cancel₀ _ (mul_self_ne_zero.mpr hgx)]
          linarith
        · rw [hG]; exact mul_nonneg hc (mul_self_nonneg _)
        · exact le_of_lt hy
  ext v
  have hbound : ∀ ε : ℝ, 0 < ε → ‖φ f v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 := by
    intro ε hε
    obtain ⟨g, hg, h0, h1⟩ := claim ε hε
    have hχ : ContDiff ℝ ∞ fun x : Space n =>
        f.1 x ^ 2 * Real.smoothTransition (‖x‖ ^ 2 - (M + 1)) :=
      ((cd f).pow 2).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))
    let h : Smooth n := ⟨_, hχ⟩
    have hh : ∀ x, h.1 x = f.1 x ^ 2 * Real.smoothTransition (‖x‖ ^ 2 - (M + 1)) := fun x => rfl
    have hφh : φ h = 0 := far φ hsa h fun x hx => by
      rw [hh, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    have hφg : φ g = 0 := (hI g).mpr hg
    have hm := qf_mono φ hsa (f * f) (algebraMap ℝ (Smooth n) ε + g + h) (fun x => by
      change f.1 x * f.1 x ≤ ε + g.1 x + h.1 x
      have hh0 : 0 ≤ h.1 x := by
        rw [hh]; exact mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)
      by_cases hx : x ∈ B
      · linarith [h1 x hx]
      · have hx' : M + 2 < ‖x‖ ^ 2 := not_le.mp hx
        have : h.1 x = f.1 x ^ 2 := by
          rw [hh, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
        linarith [h0 x]) v
    rw [qf_sq φ hsa, qf_add, qf_add, qf_const] at hm
    simpa [qf, hφh, hφg] using hm
  have hz : ‖φ f v‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hv : 0 < ‖v‖ ^ 2 + 1 := by positivity
    have h2 := hbound (δ / (‖v‖ ^ 2 + 1)) (by positivity)
    have h3 : δ / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hv]; nlinarith
    linarith
  have h4 : ‖φ f v‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hz (sq_nonneg _))
  simpa using h4

end Forward

section Backward

variable {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)

include hK

lemma bdd (f : Smooth n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : K, ‖((f.1 x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (smooth_cont f).continuousOn
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real]
  exact (hC x x.2).trans (le_abs_self C)

/-- Multiplication by a smooth function on the square-summable families over K. -/
noncomputable def mult (f : Smooth n) :
    lp (fun _ : K => ℂ) 2 →L[ℂ] lp (fun _ : K => ℂ) 2 :=
  lp.mapCLM 2 (fun x : K => ((f.1 x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (bdd hK f).choose_spec.1 (bdd hK f).choose_spec.2

lemma mult_apply (f : Smooth n) (v : lp (fun _ : K => ℂ) 2) (x : K) :
    mult hK f v x = ((f.1 x : ℝ) : ℂ) * v x := by
  simp [mult]

lemma mult_ext {S T : lp (fun _ : K => ℂ) 2 →L[ℂ] lp (fun _ : K => ℂ) 2}
    (h : ∀ v x, S v x = T v x) : S = T :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun x => h v x)

noncomputable def multHom : Smooth n →ₐ[ℝ]
    (lp (fun _ : K => ℂ) 2 →L[ℂ] lp (fun _ : K => ℂ) 2) where
  toFun := mult hK
  map_one' := mult_ext hK fun v x => by
    rw [mult_apply]
    change ((1 : ℝ) : ℂ) * v x = v x
    simp
  map_mul' f g := mult_ext hK fun v x => by
    rw [ContinuousLinearMap.mul_apply, mult_apply, mult_apply, mult_apply]
    change ((f.1 x * g.1 x : ℝ) : ℂ) * v x = _
    push_cast; ring
  map_zero' := mult_ext hK fun v x => by
    rw [mult_apply]
    change ((0 : ℝ) : ℂ) * v x = 0
    simp
  map_add' f g := mult_ext hK fun v x => by
    rw [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, mult_apply, mult_apply,
      mult_apply]
    change ((f.1 x + g.1 x : ℝ) : ℂ) * v x = _
    push_cast; ring
  commutes' c := mult_ext hK fun v x => by
    rw [mult_apply]
    exact (congrArg (fun z : lp (fun _ : K => ℂ) 2 => z x) (alg_apply c v)).symm

lemma mult_sa (f : Smooth n) : IsSelfAdjoint (multHom hK f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change inner ℂ (mult hK f v) w = inner ℂ v (mult hK f w)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [mult_apply, mult_apply, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

lemma mult_ker (f : Smooth n) : multHom hK f = 0 ↔ f ∈ vanishing K := by
  classical
  constructor
  · intro h x hx
    have h1 : mult hK f (lp.single 2 (⟨x, hx⟩ : K) (1 : ℂ)) ⟨x, hx⟩ = 0 := by
      change (multHom hK f) _ _ = 0
      rw [h]; rfl
    rw [mult_apply, lp.single_apply, Pi.single_eq_same, mul_one] at h1
    exact Complex.ofReal_eq_zero.mp h1
  · intro h
    refine mult_ext hK fun v x => ?_
    change mult hK f v x = 0
    rw [mult_apply, h x x.2]
    simp

theorem backward : HasFaithfulRep (Smooth n ⧸ vanishing K) := by
  refine ⟨lp (fun _ : K => ℂ) 2, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.liftₐ (vanishing K) (multHom hK) fun f hf => (mult_ker hK f).mpr hf, ?_, ?_⟩
  · intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact mult_sa hK f
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mult_ker hK f).mp ha)

end Backward

end OMA.S_mo_492804

open OMA.S_mo_492804 in
theorem OMA.solution : type_of% @OMA.S_mo_492804.main := by
  intro n I
  constructor
  · rintro ⟨H, _, _, _, π, hsa, hinj⟩
    refine forward (π.comp (Ideal.Quotient.mkₐ ℝ I)) (fun f => hsa _) I fun f => ?_
    change π (Ideal.Quotient.mk I f) = 0 ↔ f ∈ I
    rw [map_eq_zero_iff π hinj, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨K, hK, rfl⟩
    exact backward hK
