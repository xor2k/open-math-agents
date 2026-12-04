import OMAStatements.S_mo_433319
import Mathlib
open OMA.S_mo_433319
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace OMA433319

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

lemma support {S : Set E} {g : E → ℝ} (hg : ConvexOn ℝ S g)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {D : E →L[ℝ] ℝ}
    (hd : HasFDerivAt g D x) : g x + D (y - x) ≤ g y := by
  let l := AffineMap.lineMap (k := ℝ) x y
  have h0 : (0 : ℝ) ∈ l ⁻¹' S := by simpa [l] using hx
  have h1 : (1 : ℝ) ∈ l ⁻¹' S := by simpa [l] using hy
  have hl (t : ℝ) : l t = x + t • (y - x) := by
    simp [l, AffineMap.lineMap_apply_module, sub_smul, smul_sub]
    abel
  have hdl : HasDerivAt (g ∘ l) (D (y - x)) 0 := by
    have hh := line_deriv x (y - x) 0
    simp only [← hl] at hh
    exact (show HasFDerivAt g D (l 0) by simpa [l] using hd).comp_hasDerivAt 0 hh
  have h := (hg.comp_affineMap l).deriv_le_slope h0 h1 zero_lt_one hdl.differentiableAt
  rw [hdl.deriv, slope_def_field] at h
  simp [l] at h
  simp only [map_sub]
  linarith

lemma taylor {S : Set E} (hS : Convex ℝ S) {g : E → ℝ}
    (hd : Differentiable ℝ g) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ B * ‖y - x‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |g y - g x - fderiv ℝ g x (y - x)| ≤ B * ‖y - x‖ ^ 2 := by
  let v := y - x
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • v ∈ S := by
    convert hS hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1
      (show 1 - t + t = 1 by ring) using 1
    dsimp [v]
    simp [sub_smul, smul_sub]
    abel
  let F : ℝ → ℝ := fun t => g (x + t • v) - t * fderiv ℝ g x v
  have hF (t : ℝ) : HasDerivAt F ((fderiv ℝ g (x + t • v) - fderiv ℝ g x) v) t := by
    simpa [F, Function.comp_def, Pi.sub_def] using
      (((hd (x + t • v)).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)).sub
        ((hasDerivAt_id t).mul_const (fderiv ℝ g x v)))
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ F t‖ ≤ B * ‖v‖ ^ 2 := by
    rw [← norm_deriv_eq_norm_fderiv, (hF t).deriv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h := hL x hx (x + t • v) (hm t ht)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    calc
      _ ≤ (B * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ ≤ B * ‖v‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hB)
          (norm_nonneg v)]
  have he := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (hF t).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hh : F 1 - F 0 = g y - g x - fderiv ℝ g x v := by
    dsimp [F, v]
    simp
    ring
  rw [hh, Real.norm_eq_abs] at he
  exact (by simpa only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] using he)

end OMA433319
namespace OMA433319

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def grad (D : (ℝ × E) →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (D.comp (ContinuousLinearMap.inr ℝ ℝ E))

@[simp] lemma grad_apply (D : (ℝ × E) →L[ℝ] ℝ) (v : E) :
    inner ℝ (grad D) v = D (0, v) := by
  rw [← InnerProductSpace.toDual_apply_apply]
  simp [grad]

lemma grad_sub (D F : (ℝ × E) →L[ℝ] ℝ) : grad (D - F) = grad D - grad F := by
  simp [grad, ContinuousLinearMap.sub_comp]

lemma norm_grad (D : (ℝ × E) →L[ℝ] ℝ) : ‖grad D‖ ≤ ‖D‖ := by
  rw [grad, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound (D.comp (ContinuousLinearMap.inr ℝ ℝ E))
    (norm_nonneg D) ?_
  intro x
  simpa [Prod.norm_def] using D.le_opNorm ((0 : ℝ), x)

lemma continuous_grad : Continuous (grad : ((ℝ × E) →L[ℝ] ℝ) → E) := by
  have h : LipschitzWith 1 (grad : ((ℝ × E) →L[ℝ] ℝ) → E) := by
    apply LipschitzWith.of_dist_le_mul
    intro D F
    simpa [dist_eq_norm, grad_sub] using norm_grad (D - F)
  exact h.continuous

lemma slices {f : ℝ × E → ℝ} {D : (ℝ × E) →L[ℝ] ℝ} {p : ℝ × E}
    (h : HasFDerivAt f D p) :
    deriv (fun s => f (s, p.2)) p.1 = D (1, 0) ∧
    gradient (fun y => f (p.1, y)) p.2 = grad D := by
  have ht := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hx := (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt (x := p.2)
  have hx' : HasFDerivAt (fun y : E => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
    simpa [Pi.add_def] using hx.const_add (p.1, (0 : E))
  constructor
  · exact (h.comp_hasDerivAt p.1 ht).deriv
  · apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [grad, Function.comp_def] using h.comp p.2 hx'

lemma semisupport {f : ℝ × E → ℝ} {C : ℝ}
    (hf : ConvexOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set E))
      (fun p => f p + C * p.1 ^ 2 + C * ‖p.2‖ ^ 2))
    {p q : ℝ × E} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
    {D : (ℝ × E) →L[ℝ] ℝ} (hd : HasFDerivAt f D p) :
    f p + D (q - p) ≤ f q + 2 * |C| * ‖q - p‖ ^ 2 := by
  have ht := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := p)).pow 2
  have hx := ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := p)).norm_sq
  have hs := support hf (x := p) (y := q) ⟨hp, mem_univ _⟩ ⟨hq, mem_univ _⟩
    ((hd.add (ht.const_mul C)).add (hx.const_mul C))
  have hi := norm_add_sq_real p.2 (q.2 - p.2)
  rw [add_sub_cancel] at hi
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, Nat.reduceSub, pow_one,
    innerSL_apply_apply, two_smul] at hs
  have h₁ : (q.1 - p.1)^2 ≤ ‖q - p‖^2 := by
    have hh : |q.1 - p.1| ≤ ‖q - p‖ := le_max_left _ _
    nlinarith [sq_abs (q.1 - p.1), mul_self_le_mul_self (abs_nonneg _) hh]
  have h₂ : ‖q.2 - p.2‖^2 ≤ ‖q - p‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have h₃ : C * ((q.1 - p.1)^2 + ‖q.2 - p.2‖^2) ≤ 2 * |C| * ‖q - p‖^2 := by
    calc
      _ ≤ |C| * ((q.1 - p.1)^2 + ‖q.2 - p.2‖^2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg C)]
  change f p + C * p.1 ^ 2 + C * ‖p.2‖ ^ 2 +
      (D (q - p) + C * ((p.1 + p.1) * (q.1 - p.1)) +
        C * (inner ℝ p.2 (q.2 - p.2) + inner ℝ p.2 (q.2 - p.2))) ≤
      f q + C * q.1 ^ 2 + C * ‖q.2‖ ^ 2 at hs
  rw [hi] at hs
  linarith only [hs, h₃, show C * q.1^2 = C * p.1^2 + C * (2 * p.1) * (q.1 - p.1) +
    C * (q.1 - p.1)^2 by ring]

end OMA433319
namespace OMA433319

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lower_limit {w : ℝ × E → ℝ} {D : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ}
    {A : Set (ℝ × E)} {a b : ℝ × E} {C N k : ℝ}
    (ha : a ∈ closure A) (hw : ContinuousAt w a)
    (hN : ∀ z ∈ A, ‖D z‖ ≤ N)
    (hD : ∀ z ∈ A, |D z (b - a)| ≤ k)
    (hs : ∀ z ∈ A, w z + D z (b - z) ≤ w b + C * ‖b - z‖ ^ 2) :
    w a ≤ w b + C * ‖b - a‖ ^ 2 + k := by
  have hh : w a ≤ w b + C * ‖b - a‖ ^ 2 + k + N * ‖a - a‖ :=
    ContinuousWithinAt.closure_le (g := fun z => w b + C * ‖b - z‖ ^ 2 + k + N * ‖a - z‖)
      ha hw.continuousWithinAt (by fun_prop) (by
        intro z hz
        have h := hs z hz
        have hsplit : b - z = b - a + (a - z) := by abel
        have he : D z (b - z) = D z (b - a) + D z (a - z) := by rw [hsplit, map_add]
        rw [he] at h
        have h₁ := (abs_le.mp (hD z hz)).1
        have h₂ := (D z).le_opNorm (a - z)
        rw [Real.norm_eq_abs] at h₂
        have h₃ := mul_le_mul_of_nonneg_right (hN z hz) (norm_nonneg (a - z))
        linarith [neg_abs_le (D z (a - z))])
  simpa using hh

lemma ae_closure [MeasurableSpace E] {μ : Measure (ℝ × E)} [μ.IsOpenPosMeasure]
    [BorelSpace E] {A : Set (ℝ × E)} (hA : ∀ᵐ p ∂μ, p ∈ A)
    {U : Set (ℝ × E)} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ U) :
    p ∈ closure (A ∩ U) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let V := Metric.ball p ε ∩ U
  have hV : V ∈ 𝓝 p := inter_mem (Metric.ball_mem_nhds p hε) (hU.mem_nhds hp)
  have hn := ne_of_gt (μ.measure_pos_of_mem_nhds hV)
  have he : ∀ᵐ x ∂(μ.restrict V), x ∈ A ∩ V :=
    (ae_restrict_of_ae hA).and (ae_restrict_mem (Metric.isOpen_ball.inter hU).measurableSet)
  haveI : NeBot (ae (μ.restrict V)) := by
    rw [MeasureTheory.ae_neBot]
    exact fun h => hn (by simpa [Measure.restrict_apply, V] using congrArg (fun m : Measure (ℝ × E) => m univ) h)
  obtain ⟨x, hx, hxV⟩ := he.exists
  exact ⟨x, ⟨hx, hxV.2⟩, by simpa [dist_comm] using hxV.1⟩

end OMA433319
namespace OMA433319

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

lemma transport {μ : Measure (ℝ × E)} [μ.IsOpenPosMeasure]
    {A : Set (ℝ × E)} (hA : ∀ᵐ p ∂μ, p ∈ A)
    {w : ℝ × E → ℝ} (hw : Continuous w)
    {D : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ}
    {v : ℝ × E → ℝ × E} (hv : Continuous v) (hv₁ : ∀ p, (v p).1 = 1)
    {τ C N K M B : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hzero : ∀ x, w (0, x) = 0)
    (hb : ∀ p : ℝ × E, p.1 ∈ Ioo 0 τ → |w p| ≤ M)
    (hvB : ∀ p : ℝ × E, p.1 ∈ Ioo 0 τ → ‖(v p).2‖ ≤ B)
    (hD : ∀ p ∈ A, p.1 ∈ Ioo 0 τ → ‖D p‖ ≤ N ∧ |D p (v p)| ≤ K)
    (hs : ∀ p ∈ A, p.1 ∈ Ioo 0 τ → ∀ q : ℝ × E, q.1 ∈ Ioo 0 τ →
      w p + D p (q - p) ≤ w q + C * ‖q - p‖ ^ 2)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) (x : E) : |w (t, x)| ≤ K * t := by
  by_contra! h
  have htpos : 0 < t := ht.1
  let e := (|w (t, x)| - K * t) / (4 * t)
  have he : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  let a := e / (B + 1)
  have ha : 0 < a := div_pos he (by linarith)
  have haB : a * B ≤ e := by
    have hh : a * (B + 1) = e := div_mul_cancel₀ _ (by linarith)
    nlinarith
  let R := (M + 1) / a
  have hR : 0 < R := div_pos (by linarith) ha
  have haR : a * R = M + 1 := by rw [mul_comm]; exact div_mul_cancel₀ _ ha.ne'
  let S := Icc (0 : ℝ) t ×ˢ Metric.closedBall x R
  let F : ℝ × E → ℝ := fun p => |w p| - (K + 3 * e) * p.1 - a * ‖p.2 - x‖
  have hp₀ : (t, x) ∈ S := ⟨⟨ht.1.le, le_rfl⟩, Metric.mem_closedBall_self hR.le⟩
  have hF₀ : 0 < F (t, x) := by
    have hh : e * (4 * t) = |w (t, x)| - K * t := div_mul_cancel₀ _ (by positivity)
    dsimp [F]
    rw [sub_self, norm_zero, mul_zero, sub_zero]
    nlinarith [mul_pos he ht.1]
  obtain ⟨p, hp, hpmax⟩ := (isCompact_Icc.prod (isCompact_closedBall x R)).exists_isMaxOn
    ⟨(t, x), hp₀⟩ (show Continuous F by fun_prop).continuousOn
  have hFp : 0 < F p := hF₀.trans_le (hpmax hp₀)
  have hpT : p.1 ∈ Ioo 0 τ := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2.trans_lt ht.2⟩
    intro hh
    have hz : w p = 0 := by
      have hη : (0, p.2) = p := Prod.ext hh rfl
      simpa only [hη] using hzero p.2
    dsimp [F] at hFp
    rw [hz, ← hh, abs_zero, mul_zero, sub_zero] at hFp
    linarith [mul_nonneg ha.le (norm_nonneg (p.2 - x))]
  have hpR : ‖p.2 - x‖ < R := by
    have hh := hp.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hh
    refine lt_of_le_of_ne hh ?_
    intro hEq
    have hbp := hb p hpT
    dsimp [F] at hFp
    rw [hEq, haR] at hFp
    nlinarith [mul_nonneg (show 0 ≤ K + 3 * e by linarith) hpT.1.le]
  let U := {z : ℝ × E | z.1 ∈ Ioo 0 τ} ∩ {z | N * ‖v z - v p‖ < e}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hpU : p ∈ U := ⟨hpT, by simp [he]⟩
  have hfixed (z : ℝ × E) (hz : z ∈ A ∩ U) : |D z (v p)| ≤ K + e := by
    obtain ⟨hzN, hzD⟩ := hD z hz.1 hz.2.1
    have heval := (D z).le_opNorm (v p - v z)
    rw [Real.norm_eq_abs, norm_sub_rev] at heval
    have hprod := mul_le_mul_of_nonneg_right hzN (norm_nonneg (v z - v p))
    have herr : N * ‖v z - v p‖ < e := hz.2.2
    have hsplit : v p = v z + (v p - v z) := by abel
    calc
      _ = |D z (v z) + D z (v p - v z)| := by
        conv_lhs => rw [hsplit, map_add]
      _ ≤ _ := (abs_add_le ..).trans (by linarith)
  let q := fun δ : ℝ => p - δ • v p
  have hqcont : Continuous q := by fun_prop
  have hqzero : q 0 = p := by simp [q]
  have hloc : ∀ᶠ δ : ℝ in 𝓝 0, q δ ∈ U ∧ ‖(q δ).2 - x‖ < R := by
    change ∀ᶠ δ : ℝ in 𝓝 0, q δ ∈ U ∩ {z | ‖z.2 - x‖ < R}
    apply hqcont.continuousAt.eventually_mem
    rw [hqzero]
    exact (hU.inter (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨hpU, hpR⟩
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp hloc
  let δ := min (r / 2) (e / (2 * (C * ‖v p‖ ^ 2 + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos he (by positivity))
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδC : C * (δ * ‖v p‖)^2 < e * δ := by
    have hde : δ ≤ e / (2 * (C * ‖v p‖ ^ 2 + 1)) := min_le_right _ _
    have hb' : 0 < 2 * (C * ‖v p‖ ^ 2 + 1) := by positivity
    have hde' := (le_div_iff₀ hb').mp hde
    have H : C * ‖v p‖^2 * δ < e := by
      nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg ‖v p‖)) hδ.le]
    have hmult := mul_lt_mul_of_pos_right H hδ
    calc
      C * (δ * ‖v p‖)^2 = (C * ‖v p‖^2 * δ) * δ := by ring
      _ < _ := hmult
  have hqU := hloc (y := δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδr)
  have hqfst : (q δ).1 = p.1 - δ := by simp [q, hv₁, smul_eq_mul]
  have hqS : q δ ∈ S := by
    refine ⟨⟨hqU.1.1.1.le, ?_⟩, Metric.mem_closedBall.mpr ?_⟩
    · rw [hqfst]; exact (sub_le_self _ hδ.le).trans hp.1.2
    · simpa [dist_eq_norm] using hqU.2.le
  have hdiff : q δ - p = -(δ • v p) := by dsimp [q]; abel
  have hdiff' : p - q δ = δ • v p := by rw [← neg_sub, hdiff, neg_neg]
  have hn : ‖q δ - p‖ = δ * ‖v p‖ := by rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hn' : ‖p - q δ‖ = δ * ‖v p‖ := by rw [norm_sub_rev, hn]
  have hN (z : ℝ × E) (hz : z ∈ A ∩ U) := (hD z hz.1 hz.2.1).1
  have hleft := lower_limit (ae_closure hA hU hpU) hw.continuousAt hN
    (a := p) (b := q δ) (k := δ * (K + e)) (by
      intro z hz
      rw [hdiff, map_neg, abs_neg, map_smul, smul_eq_mul, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (hfixed z hz) hδ.le)
    (fun z hz => hs z hz.1 hz.2.1 (q δ) hqU.1.1)
  have hright := lower_limit (ae_closure hA hU hqU.1) hw.continuousAt hN
    (a := q δ) (b := p) (k := δ * (K + e)) (by
      intro z hz
      rw [hdiff', map_smul, smul_eq_mul, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (hfixed z hz) hδ.le)
    (fun z hz => hs z hz.1 hz.2.1 p hpT)
  rw [hn] at hleft
  rw [hn'] at hright
  have habs : |w p| - |w (q δ)| ≤ C * (δ * ‖v p‖)^2 + δ * (K + e) := by
    refine (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ⟨?_, ?_⟩))
    · linarith
    · linarith
  have hspace : ‖(q δ).2 - x‖ - ‖p.2 - x‖ ≤ δ * B := by
    refine (norm_sub_norm_le _ _).trans ?_
    have hq₂ : ((q δ).2 - x) - (p.2 - x) = -(δ • (v p).2) := by
      change p.2 - δ • (v p).2 - x - (p.2 - x) = _
      abel
    rw [hq₂, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hvB p hpT) hδ.le
  have hm := hpmax hqS
  change F (q δ) ≤ F p at hm
  dsimp only [F] at hm
  rw [hqfst] at hm
  nlinarith [mul_le_mul_of_nonneg_left hspace ha.le,
    mul_le_mul_of_nonneg_left haB hδ.le]

end OMA433319
open OMA433319

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_433319.main := by
  intro d H hH f hf hs hi hP T u hu hinit
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (ℝ × E) := Icc 0 T ×ˢ univ
  let P : Set (ℝ × E) := Ici 0 ×ˢ univ
  let Q : Set (ℝ × E) := Ioi 0 ×ˢ univ
  have hQo : IsOpen Q := isOpen_Ioi.prod isOpen_univ
  obtain ⟨L, hL⟩ := hf
  obtain ⟨g, hg, hfg⟩ := hL.extend_real
  obtain ⟨C, hC⟩ := hs
  obtain ⟨hT, hu, ⟨J, hJ⟩, ⟨I, hI⟩, hPu⟩ := hu
  have hud := hu.differentiable (by norm_num)
  have huc := hu.continuous_fderiv (by norm_num)
  have hHc : ContDiff ℝ 2 H := hH.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hHd := hHc.differentiable (by norm_num)
  have hHH : ContDiff ℝ 1 (fderiv ℝ H) := hHc.fderiv_right (by norm_num)
  have huu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hSconv : Convex ℝ S := (convex_Icc 0 T).prod convex_univ
  have hJ' (p : ℝ × E) (hp : p ∈ S) : ‖fderiv ℝ u p‖ ≤ |J| :=
    (hJ p.1 hp.1 p.2).trans (le_abs_self J)
  have hI' (p : ℝ × E) (hp : p ∈ S) : ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ |I| := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
    exact (hI p.1 hp.1 p.2).trans (le_abs_self I)
  have htayU {p q : ℝ × E} (hp : p ∈ S) (hq : q ∈ S) :=
    taylor hSconv hud (abs_nonneg I)
      (fun z hz y hy => hSconv.norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => huu.differentiable (by norm_num) a) hI' hz hy) hp hq
  have hgconv : ConvexOn ℝ P (fun p => g p + C * p.1 ^ 2 + C * ‖p.2‖ ^ 2) := by
    refine ⟨hC.1, ?_⟩
    intro x hx y hy a b ha hb hab
    dsimp only
    rw [← hfg hx, ← hfg hy, ← hfg (hC.1 hx hy ha hb hab)]
    exact hC.2 hx hy ha hb hab
  let w : ℝ × E → ℝ := fun p => g p - u p
  let D : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ := fun p => fderiv ℝ g p - fderiv ℝ u p
  have hw : Continuous w := hg.continuous.sub hu.continuous
  have hw0 (x : E) : w (0, x) = 0 := by
    dsimp [w]
    rw [hinit, hfg (show (0, x) ∈ P from ⟨show (0 : ℝ) ≤ 0 from le_rfl, mem_univ _⟩), sub_self]
  let R : ℝ := (L : ℝ) + |J| + 1
  let V : Set E := Metric.closedBall 0 R
  have hV : IsCompact V := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hV.exists_bound_of_continuousOn
    (hHc.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K, hK⟩ := hV.exists_bound_of_continuousOn
    (hHH.continuous_fderiv (by norm_num)).continuousOn
  have htayH {p q : E} (hp : p ∈ V) (hq : q ∈ V) :=
    taylor (convex_closedBall 0 R) hHd (abs_nonneg K)
      (fun z hz y hy => (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => hHH.differentiable (by norm_num) a)
        (fun a ha => (hK a ha).trans (le_abs_self K)) hz hy) hp hq
  let c : ℝ := 2 * |C| + |I| + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let k : ℝ := |K| * (8 * c)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let τ : ℝ := min T (1 / (2 * (k + 1)))
  have hτ : 0 < τ := lt_min hT (by positivity)
  have hτT : τ ≤ T := min_le_left _ _
  have hτk : k * τ < 1 := by
    have hh : τ ≤ 1 / (2 * (k + 1)) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0 < 2 * (k + 1) by positivity)).mp hh
    nlinarith
  have hstrip (p : ℝ × E) (hp : p.1 ∈ Ioo 0 τ) : p ∈ S :=
    ⟨⟨hp.1.le, hp.2.le.trans hτT⟩, mem_univ _⟩
  let A : Set (ℝ × E) := {p | DifferentiableAt ℝ g p ∧ (p ∈ Q →
    deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0)}
  have : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure E)
  have hA : ∀ᵐ p ∂(volume : Measure (ℝ × E)), p ∈ A :=
    (LipschitzWith.ae_differentiableAt (μ := (volume : Measure (ℝ × E))) hg).and
      ((ae_restrict_iff' hQo.measurableSet).mp hP)
  have hsupport (p : ℝ × E) (hp : p ∈ A) (hpt : p.1 ∈ Ioo 0 τ)
      (q : ℝ × E) (hqt : q.1 ∈ Ioo 0 τ) :
      w p + D p (q - p) ≤ w q + c * ‖q - p‖^2 := by
    have h₁ := semisupport hgconv hpt.1.le hqt.1.le
      ((show DifferentiableAt ℝ g p from hp.1).hasFDerivAt)
    have h₂ := (abs_le.mp (htayU (hstrip p hpt) (hstrip q hqt))).2
    have h₃ : (2 * |C| + |I|) * ‖q - p‖^2 ≤ c * ‖q - p‖^2 :=
      mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (sq_nonneg _)
    dsimp [w, D]
    rw [sub_apply]
    linarith
  let W : Set ℝ := {a | ∃ p : ℝ × E, p.1 ∈ Ioo 0 τ ∧ a = |w p|}
  have hWne : W.Nonempty := ⟨|w (τ / 2, 0)|, (τ / 2, 0),
    ⟨by linarith, by linarith⟩, rfl⟩
  have hWbdd : BddAbove W := by
    refine ⟨R * T, ?_⟩
    rintro a ⟨p, hp, rfl⟩
    have hg' := hg.dist_le_mul p (0, p.2)
    rw [dist_eq_norm p (0, p.2), Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hg'
    simp [Real.norm_eq_abs, abs_of_pos hp.1, dist_eq_norm] at hg'
    have hu' := hSconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hud z) hJ' (x := (0, p.2)) (y := p)
      ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩ (hstrip p hp)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hu'
    simp [Real.norm_eq_abs, abs_of_pos hp.1] at hu'
    rw [max_eq_left hp.1.le] at hg' hu'
    have he : w p = (g p - g (0, p.2)) - (u p - u (0, p.2)) := by
      have hh := hw0 p.2
      dsimp [w] at hh ⊢
      linarith
    have hh := (abs_sub_le (g p - g (0, p.2)) 0 (u p - u (0, p.2)))
    rw [sub_zero, zero_sub, abs_neg] at hh
    rw [he]
    calc
      _ ≤ ((L : ℝ) + |J|) * p.1 := by linarith
      _ ≤ R * T := by
        dsimp [R]
        nlinarith [mul_le_mul_of_nonneg_left (hp.2.le.trans hτT)
          (show 0 ≤ (L : ℝ) + |J| by positivity)]
  let M := sSup W
  have hMw (p : ℝ × E) (hp : p.1 ∈ Ioo 0 τ) : |w p| ≤ M :=
    le_csSup hWbdd ⟨p, hp, rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hMw (τ / 2, 0) ⟨by linarith, by linarith⟩)
  let G : (ℝ × E) → E := fun p => grad (fderiv ℝ u p)
  let v : (ℝ × E) → ℝ × E := fun p => (1, -grad ((fderiv ℝ H (G p)).comp
    (ContinuousLinearMap.snd ℝ ℝ E)))
  have hG : Continuous G := continuous_grad.comp huc
  have hGmem (p : ℝ × E) (hp : p.1 ∈ Ioo 0 τ) : G p ∈ V := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_grad _).trans ((hJ' p (hstrip p hp)).trans (by dsimp [R]; linarith [L.coe_nonneg]))
  have hvel : Continuous v := by
    have hcont : Continuous fun p => fderiv ℝ H (G p) :=
      (hHc.continuous_fderiv (by norm_num)).comp hG
    have hh : Continuous fun p => (fderiv ℝ H (G p)).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      fun_prop
    exact continuous_const.prodMk (continuous_grad.comp hh).neg
  have hvelB (p : ℝ × E) (hp : p.1 ∈ Ioo 0 τ) : ‖(v p).2‖ ≤ |B| := by
    dsimp [v]
    rw [norm_neg]
    refine (norm_grad _).trans ?_
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg B)
    intro z
    change ‖fderiv ℝ H (G p) z.2‖ ≤ |B| * ‖z‖
    refine ((fderiv ℝ H (G p)).le_opNorm z.2).trans ?_
    exact mul_le_mul ((hB (G p) (hGmem p hp)).trans (le_abs_self B))
      (le_max_right _ _) (norm_nonneg _) (abs_nonneg _)
  have hsmallgrad (p : ℝ × E) (hp : p ∈ A) (ht : p.1 ∈ Ioo 0 τ) :
      ‖grad (D p)‖^2 ≤ 8 * c * M := by
    let a : ℝ := 1 / (2 * c)
    have ha : 0 < a := by positivity
    have hac : a * (2 * c) = 1 := div_mul_cancel₀ _ (by positivity)
    let q : ℝ × E := (p.1, p.2 + a • grad (D p))
    have hq : q.1 ∈ Ioo 0 τ := ht
    have he : q - p = (0, a • grad (D p)) := by
      ext <;> simp [q]
    have hn : ‖q - p‖ = a * ‖grad (D p)‖ := by
      rw [he, Prod.norm_def]
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      positivity
    have hd : D p (q - p) = a * ‖grad (D p)‖^2 := by
      rw [he]
      have hh : (0, a • grad (D p)) = a • ((0 : ℝ), grad (D p)) := by
        ext <;> simp
      rw [hh]
      rw [map_smul, smul_eq_mul, ← grad_apply, real_inner_self_eq_norm_sq]
    have hh := hsupport p hp ht q hq
    rw [hd, hn] at hh
    have hhigh := (abs_le.mp (hMw q hq)).2
    have hlow := (abs_le.mp (hMw p ht)).1
    have hca : c * a ^ 2 = a / 2 := by nlinarith [congrArg (fun z : ℝ => z * a) hac]
    have hex : c * (a * ‖grad (D p)‖)^2 = (a / 2) * ‖grad (D p)‖^2 := by
      rw [← hca]; ring
    rw [hex] at hh
    have hj : a * (‖grad (D p)‖ ^ 2) ≤ 4 * M := by linarith
    have hj' := mul_le_mul_of_nonneg_right hj (show 0 ≤ 2 * c by positivity)
    calc
      _ = (a * (2 * c)) * ‖grad (D p)‖ ^ 2 := by rw [hac, one_mul]
      _ ≤ _ := by nlinarith only [hj']
  have hDP (p : ℝ × E) (hp : p ∈ A) (ht : p.1 ∈ Ioo 0 τ) :
      ‖D p‖ ≤ (L : ℝ) + |J| ∧ |D p (v p)| ≤ k * M := by
    have hgN : ‖fderiv ℝ g p‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg
    refine ⟨(norm_sub_le _ _).trans (add_le_add hgN (hJ' p (hstrip p ht))), ?_⟩
    have hpQ : p ∈ Q := ⟨ht.1, mem_univ _⟩
    have heq : f =ᶠ[𝓝 p] g := by
      filter_upwards [hQo.mem_nhds hpQ] with z hz
      exact hfg ⟨(show 0 < z.1 from hz.1).le, mem_univ _⟩
    have hdg : HasFDerivAt g (fderiv ℝ g p) p := hp.1.hasFDerivAt
    have hdf : HasFDerivAt f (fderiv ℝ g p) p := hdg.congr_of_eventuallyEq heq
    have hpf := hp.2 hpQ
    have hpu := hPu p.1 (hstrip p ht).1 p.2
    rw [(slices hdf).1, (slices hdf).2] at hpf
    rw [(slices (hud p).hasFDerivAt).1, (slices (hud p).hasFDerivAt).2] at hpu
    let g₁ := grad (fderiv ℝ g p)
    have hgmem : g₁ ∈ V := by
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      exact (norm_grad _).trans (hgN.trans (by dsimp [R]; linarith [abs_nonneg J]))
    have hgrad : grad (D p) = g₁ - G p := grad_sub _ _
    have hsplit : v p = (1, (0 : E)) + (0, (v p).2) := by simp [v]
    have heval : D p (v p) =
        H g₁ - H (G p) - fderiv ℝ H (G p) (g₁ - G p) := by
      conv_lhs => rw [hsplit, map_add]
      have htime : D p (1, 0) = H g₁ - H (G p) := by
        change (fderiv ℝ g p) (1, 0) - (fderiv ℝ u p) (1, 0) = _
        dsimp [g₁, G]
        linarith
      rw [htime, ← grad_apply]
      have hh : inner ℝ (grad (D p)) (v p).2 =
          -fderiv ℝ H (G p) (g₁ - G p) := by
        rw [real_inner_comm, hgrad]
        simp [v]
      rw [hh]
      ring
    rw [heval]
    refine (htayH (hGmem p ht) hgmem).trans ?_
    rw [← hgrad]
    exact mul_le_mul_of_nonneg_left (hsmallgrad p hp ht) (abs_nonneg K) |>.trans_eq (by dsimp [k]; ring)
  have hbound (p : ℝ × E) (hp : p.1 ∈ Ioo 0 τ) : |w p| ≤ (k * M) * p.1 := by
    have hh := transport hA hw hvel (fun p => rfl) hc.le (mul_nonneg hk hM)
      hM (abs_nonneg B) hw0 hMw hvelB hDP hsupport hp p.2
    simpa using hh
  have hcontr : M ≤ k * M * τ := by
    apply csSup_le hWne
    rintro a ⟨p, hp, rfl⟩
    exact (hbound p hp).trans (mul_le_mul_of_nonneg_left hp.2.le (mul_nonneg hk hM))
  have hMz : M = 0 := by
    by_contra hn
    have hm : 0 < M := lt_of_le_of_ne hM (Ne.symm hn)
    nlinarith [mul_lt_mul_of_pos_right hτk hm]
  refine ⟨τ / 2, by linarith, (by linarith : τ / 2 ≤ τ).trans hτT, ?_⟩
  intro t ht x
  have hfge : f (t, x) = g (t, x) := hfg ⟨ht.1, mem_univ _⟩
  rw [hfge]
  by_cases hh : t = 0
  · subst t
    exact sub_eq_zero.mp (hw0 x)
  · have hb := hMw (t, x) ⟨lt_of_le_of_ne ht.1 (Ne.symm hh), by linarith [ht.2]⟩
    rw [hMz, abs_nonpos_iff] at hb
    exact sub_eq_zero.mp hb
