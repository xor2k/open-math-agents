import OMAStatements.S_arxiv_2002_05309

open OMA.S_arxiv_2002_05309

namespace OMA.S_arxiv_2002_05309

lemma strongConvex_min_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : E → ℝ} {μ : ℝ} (hg : StrongConvexOn X μ g)
    {p q : E} (hp : p ∈ X) (hq : q ∈ X)
    (hmin : ∀ x ∈ X, g p ≤ g x) :
    μ / 2 * ‖q - p‖ ^ 2 ≤ g q - g p := by
  let c := μ / 2 * ‖q - p‖ ^ 2
  let d := g q - g p
  change c ≤ d
  by_contra! hdc
  have hd : 0 ≤ d := sub_nonneg.mpr (hmin q hq)
  have hc : 0 < c := hd.trans_lt hdc
  let t := (c - d) / (2 * c)
  have ht : 0 < t := div_pos (sub_pos.mpr hdc) (by positivity)
  have ht_one : t ≤ 1 := by
    change (c - d) / (2 * c) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 2 * c)).2
    linarith
  have hsum : 1 - t + t = 1 := sub_add_cancel 1 t
  have hmem := hg.1 hp hq (sub_nonneg.mpr ht_one) ht.le hsum
  have hseg := hg.2 hp hq (sub_nonneg.mpr ht_one) ht.le hsum
  have hbound := (hmin _ hmem).trans hseg
  simp only [smul_eq_mul, norm_sub_rev p q] at hbound
  change g p ≤ (1 - t) * g p + t * g q - (1 - t) * t * c at hbound
  have hmul : t * ((1 - t) * c) ≤ t * d := by
    dsimp only [d]
    linarith only [hbound]
  have hle := le_of_mul_le_mul_left hmul ht
  have htc : t * (2 * c) = c - d := div_mul_cancel₀ _ (by positivity)
  linarith only [hle, htc, hdc]

lemma strongConcave_max_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : E → ℝ} {μ : ℝ} (hg : StrongConcaveOn X μ g)
    {p q : E} (hp : p ∈ X) (hq : q ∈ X)
    (hmax : ∀ x ∈ X, g x ≤ g p) :
    μ / 2 * ‖q - p‖ ^ 2 ≤ g p - g q := by
  have hn := strongConvex_min_growth hg.neg hp hq (fun x hx ↦ neg_le_neg (hmax x hx))
  simpa only [Pi.neg_apply, neg_sub_neg] using hn

lemma weighted_sq_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    (p q s : E) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ / 4 * ‖q - p‖ ^ 2 ≤ μ / 2 * ‖p - s‖ ^ 2 + μ / 2 * ‖q - s‖ ^ 2 := by
  have htriangle : ‖q - p‖ ≤ ‖q - s‖ + ‖p - s‖ := by
    calc
      ‖q - p‖ = ‖(q - s) + (s - p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - s‖ + ‖s - p‖ := norm_add_le _ _
      _ = ‖q - s‖ + ‖p - s‖ := by rw [norm_sub_rev s p]
  calc
    μ / 4 * ‖q - p‖ ^ 2 ≤ μ / 4 * (‖q - s‖ + ‖p - s‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htriangle 2)
        (by positivity)
    _ ≤ _ := by
      have h := mul_nonneg (div_nonneg hμ (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg (‖q - s‖ - ‖p - s‖))
      linarith only [h]

end OMA.S_arxiv_2002_05309

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309.main := by
  intro E F _ _ _ _ X Y f μ lam hμ hlam hconv hconc
    xs x₀ x₁ u₀ u₁ ys y₀ y₁ v₀ v₁ hxs hys hx₀ hx₁ hy₀ hy₁ hu₀ hu₁ hv₀ hv₁
    hsx hsy hmin₀ hmin₁ hmax₀ hmax₁
  have hx₀_growth := strongConvex_min_growth (hconv ys hys) hxs hx₀ hsx
  have hy₀_growth := strongConcave_max_growth (hconc xs hxs) hys hy₀ hsy
  have hu₁_growth := strongConvex_min_growth (hconv y₁ hy₁) hu₁ hxs hmin₁
  have hv₁_growth := strongConcave_max_growth (hconc x₁ hx₁) hv₁ hys hmax₁
  rw [norm_sub_rev xs u₁] at hu₁_growth
  rw [norm_sub_rev ys v₁] at hv₁_growth
  have hgap₀ :
      μ / 2 * ‖x₀ - xs‖ ^ 2 + lam / 2 * ‖y₀ - ys‖ ^ 2 ≤
        f x₀ v₀ - f u₀ y₀ := by
    linarith only [hx₀_growth, hy₀_growth, hmax₀ ys hys, hmin₀ xs hxs]
  have hgap₁ :
      μ / 2 * ‖u₁ - xs‖ ^ 2 + lam / 2 * ‖v₁ - ys‖ ^ 2 ≤
        f x₁ v₁ - f u₁ y₁ := by
    linarith only [hu₁_growth, hv₁_growth, hsx x₁ hx₁, hsy y₁ hy₁]
  linarith only [hgap₀, hgap₁, weighted_sq_norm_sub_le x₀ u₁ xs hμ.le,
    weighted_sq_norm_sub_le y₀ v₁ ys hlam.le]
