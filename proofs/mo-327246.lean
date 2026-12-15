import OMAStatements.S_mo_327246
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open OMA.S_mo_327246 Set ContDiff
open scoped RealInnerProductSpace

namespace Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {k : ℕ} {L ε s t : ℝ}

lemma variation (hs : s ∈ Icc (-L) L) (ht : t ∈ Icc (-L) L)
    (h : parallelBounds A k L ε) (j : ℕ) (hj : j < k) :
    ‖iteratedDeriv j A t - iteratedDeriv j A s‖ ≤ ε * |t - s| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (h j hj z hz).1)
    (fun z hz => by rw [← iteratedDeriv_succ]; exact (h j hj z hz).2)
    (convex_Icc _ _) hs ht

lemma fixed (hk : 0 < k) (hs : s ∈ Icc (-L) L) (ht : t ∈ Icc (-L) L)
    (h : ∀ ε > 0, parallelBounds A k L ε) : A t = A s := by
  have hzero : parallelBounds A k L 0 := by
    intro j hj z hz
    refine ⟨(h 1 one_pos j hj z hz).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    rw [zero_add]
    exact (h ε he j hj z hz).2
  simpa only [iteratedDeriv_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using
    variation hs ht hzero 0 hk

lemma axis (hv : ‖A t - A s‖ ≤ ε * |t - s|) (e : E) (he : cylinder (A s) e ε) :
    ((∀ v, ‖v‖ = 1 → ‖A s v - v‖ ≤ ε) → 1 ≤ 2 * ε) ∧
    (∀ d, cylinder (A t) d ε → ‖e - ⟪d,e⟫ • d‖ ≤ ε * (2 + |t - s|)) := by
  have hse : ‖A s e‖ ≤ ε := by
    simpa [real_inner_self_eq_norm_sq, he.1] using he.2 e he.1
  constructor
  · intro h
    have hh := dist_triangle_left e 0 (A s e)
    rw [dist_zero_right, he.1, dist_zero_right, dist_eq_norm] at hh
    linarith [h e he.1]
  · intro d hd
    have hdiff := (A t - A s).le_opNorm e
    change ‖A t e - A s e‖ ≤ ‖A t - A s‖ * ‖e‖ at hdiff
    rw [he.1, mul_one] at hdiff
    have hh := dist_triangle4 (e - ⟪d,e⟫ • d) (A t e) (A s e) 0
    rw [dist_zero_right, dist_zero_right, dist_comm _ (A t e),
      dist_eq_norm, dist_eq_norm] at hh
    linarith [hd.2 e he.1]

lemma primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = c ∧ ∀ s, HasDerivAt g (f s) s := by
  let g := fun s : ℝ => c + ∫ y in (0 : ℝ)..s, f y
  have hg (s : ℝ) : HasDerivAt g (f s) s :=
    (hf.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add c
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun s => (hg s).differentiableAt, ?_⟩,
    by simp [g], hg⟩
  rw [show deriv g = f from funext fun s => (hg s).deriv]
  exact hf

lemma wave (δ L M : ℝ) (hδ : 0 < δ) (hL : 1 ≤ L) :
    ∃ θ κ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ M < deriv κ 0 ∧
      ∀ s, HasDerivAt θ (-κ s) s ∧ |κ s| ≤ δ ∧ |θ s| ≤ δ / L := by
  obtain ⟨w, hw⟩ := exists_gt (max L (M / δ))
  have hLw := (le_max_left _ _).trans hw.le
  have hL0 := lt_of_lt_of_le zero_lt_one hL
  have hw0 := hL0.trans_le hLw
  have hm := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hw)
  let θ := fun s : ℝ => δ / w * Real.cos (w * s)
  let κ := fun s : ℝ => δ * Real.sin (w * s)
  have hw' (s : ℝ) : HasDerivAt (fun y : ℝ => w * y) w s := by
    simpa using (hasDerivAt_id' s).const_mul w
  refine ⟨θ, κ, contDiff_const.mul (contDiff_const.mul contDiff_id).cos, ?_, ?_⟩
  · have hk : HasDerivAt κ (δ * w) 0 := by
      simpa [κ] using (hw' 0).sin.const_mul δ
    rw [hk.deriv, mul_comm]
    exact hm
  intro s
  refine ⟨?_, ?_, ?_⟩
  · have eq : -κ s = δ / w * (-Real.sin (w * s) * w) := by
      dsimp [κ]
      field_simp
    rw [eq]
    exact (hw' s).cos.const_mul _
  · dsimp [κ]
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  · have hq := div_pos hδ hw0
    dsimp [θ]
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_of_le_one_right hq.le (Real.abs_cos_le_one _)).trans
      (div_le_div_of_nonneg_left hδ.le hL0 hLw)

lemma radius {δ L : ℝ} {r θ : ℝ → ℝ} (hδ : 0 < δ) (hL : 1 ≤ L)
    (hθ : ∀ s, |θ s| ≤ δ / L) (hr : ∀ s, HasDerivAt r (Real.sin (θ s)) s)
    (hr0 : r 0 = 1) (s : ℝ) (hs : |s| ≤ L) : |r s - 1| ≤ δ := by
  have hL0 := lt_of_lt_of_le zero_lt_one hL
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖deriv r z‖ ≤ δ / L := by
    rw [(hr z).deriv, Real.norm_eq_abs]
    exact Real.abs_sin_le_abs.trans (hθ z)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hr z).differentiableAt) hb (convex_univ)
    (mem_univ 0) (mem_univ s)
  rw [hr0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hs (div_pos hδ hL0).le).trans
    (div_mul_cancel₀ δ hL0.ne').le)

lemma angular {δ a b : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (ha : |a| ≤ δ) (hb : |b - 1| ≤ δ) :
    0 < Real.cos a ∧ 0 < b ∧ |Real.cos a / b - 1| ≤ 4 * δ := by
  have hc : |Real.cos a - 1| ≤ δ := by
    have h := Real.lipschitzWith_cos.dist_le_mul a 0
    simp [Real.dist_eq] at h
    exact h.trans ha
  have hb' : 1 / 2 ≤ b := by linarith [(abs_le.mp hb).1]
  have hb0 : 0 < b := by linarith
  refine ⟨by linarith [(abs_le.mp hc).1], hb0, ?_⟩
  rw [div_sub_one hb0.ne', abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
  have ht := abs_sub_le (Real.cos a) 1 b
  rw [abs_sub_comm 1 b] at ht
  nlinarith [mul_le_mul_of_nonneg_left hb' hδ.le]

lemma build (δ L M : ℝ) (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (hL : 1 ≤ L) :
    profile δ L M := by
  obtain ⟨θ, κ, hθ, hm, hw⟩ := wave δ L M hδ hL
  obtain ⟨x, hx, _, dx⟩ := primitive hθ.cos 0
  obtain ⟨r, hr, hr0, dr⟩ := primitive hθ.sin 1
  refine ⟨x, r, θ, κ, hx, hr, hθ, hr0, hm, ?_⟩
  intro s hs
  obtain ⟨dθ, hk, ha⟩ := hw s
  have hb := radius hδ hL (fun z => (hw z).2.2) dr hr0 s hs
  obtain ⟨hc, hp, hang⟩ := angular hδ hhalf (ha.trans (div_le_self hδ.le hL)) hb
  refine ⟨dx s, dr s, dθ, hc, hp, hb, hk, hang, ?_⟩
  intro F _ _ u v
  refine ⟨(dx s).prodMk ((dr s).smul_const u), ?_, ?_⟩
  · simpa only [Pi.neg_apply, Prod.smul_mk, smul_eq_mul, smul_smul, mul_neg, neg_mul, neg_neg, mul_comm]
      using HasDerivAt.prodMk dθ.sin.neg (dθ.cos.smul_const u)
  · rw [smul_smul, div_mul_cancel₀ _ hp.ne']

end Neck

theorem OMA.solution : type_of% @OMA.S_mo_327246.main := by
  refine ⟨?_, Neck.build⟩
  intro E _ _ A k L s t hk hs ht
  refine ⟨?_, Neck.fixed hk hs ht⟩
  intro ε h
  have hv := Neck.variation hs ht h
  refine ⟨hv, Neck.axis ?_⟩
  simpa only [iteratedDeriv_zero] using hv 0 hk
