import OMAStatements.S_mo_314696
import Mathlib

/-!
The embedding is compact. The bounds on the first space and time derivatives make the
functions uniformly Lipschitz on the rectangle. A Lipschitz extension to the plane, clamped
to the sup bound, restricts to an equicontinuous bounded family on the closed rectangle, so
Arzela-Ascoli gives a uniformly convergent subsequence. Uniform convergence together with
the uniform Lipschitz bounds gives convergence of both Hölder seminorms by interpolation,
since the exponents are below one.
-/

namespace OMA.P_mo_314696

open OMA.S_mo_314696 Set Filter Topology

lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]; constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

/-- Interpolation: a quantity bounded by `A` and by `B` is bounded by `A ^ (1 - θ) * B ^ θ`. -/
lemma interp {X A B θ : ℝ} (hX : 0 ≤ X) (hA : X ≤ A) (hB : X ≤ B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    X ≤ A ^ (1 - θ) * B ^ θ := by
  rcases hX.eq_or_lt with rfl | hX'
  · exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  · calc X = X ^ (1 - θ) * X ^ θ := by rw [← Real.rpow_add hX']; simp
      _ ≤ A ^ (1 - θ) * B ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hX hA (by linarith)) (Real.rpow_le_rpow hX hB h0)
          (Real.rpow_nonneg hX _) (Real.rpow_nonneg (hX.trans hA) _)

/-- Mean value theorem in the space variable. -/
lemma lip_x {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f)
    {x y t : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ Ioo 0 T) :
    |f (x, t) - f (y, t)| ≤ C * |x - y| := by
  have := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f := fun x => f (x, t)) (C := C)
    (fun z hz => (hf.1 (z, t) ⟨hz, ht⟩).1)
    (fun z hz => by
      have := hf.2.2.1.1 (z, t) ⟨hz, ht⟩
      simpa [spaceDeriv, Real.norm_eq_abs] using this) hy hx
  simpa [Real.norm_eq_abs] using this

/-- Mean value theorem in the time variable. -/
lemma lip_t {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f)
    {x t s : ℝ} (hx : x ∈ Ioo a b) (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) :
    |f (x, t) - f (x, s)| ≤ C * |t - s| := by
  have := (convex_Ioo 0 T).norm_image_sub_le_of_norm_deriv_le (f := fun t => f (x, t)) (C := C)
    (fun z hz => (hf.1 (x, z) ⟨hx, hz⟩).2.2)
    (fun z hz => by
      have := hf.2.2.2.2.1 (x, z) ⟨hx, hz⟩
      simpa [timeDeriv, Real.norm_eq_abs] using this) hs ht
  simpa [Real.norm_eq_abs] using this

lemma lip_on {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f) (hC : 0 ≤ C) :
    LipschitzOnWith ⟨2 * C, by positivity⟩ f (rectangle a b T) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, s⟩ ⟨hy, hs⟩
  show |f (x, t) - f (y, s)| ≤ 2 * C * max |x - y| |t - s|
  have h1 := lip_x hf hx hy ht
  have h2 := lip_t hf hy ht hs
  have h3 : |f (x, t) - f (y, s)| ≤ |f (x, t) - f (y, t)| + |f (y, t) - f (y, s)| :=
    abs_sub_le _ _ _
  have e1 : |x - y| ≤ max |x - y| |t - s| := le_max_left _ _
  have e2 : |t - s| ≤ max |x - y| |t - s| := le_max_right _ _
  nlinarith

theorem main' : type_of% @OMA.S_mo_314696.main := by
  intro a b T σ hab hT hσ0 hσ1 u C hC hu
  classical
  set L : NNReal := ⟨2 * C, by positivity⟩ with hL
  have hlip : ∀ n, LipschitzOnWith L (u n) (rectangle a b T) := fun n => lip_on (hu n) hC
  choose g hgL hgEq using fun n => (hlip n).extend_real
  let h : ℕ → ℝ × ℝ → ℝ := fun n p => max (-C) (min C (g n p))
  have hhL : ∀ n, LipschitzWith L (h n) := fun n => ((hgL n).const_min C).const_max (-C)
  have hhEq : ∀ n, ∀ p ∈ rectangle a b T, h n p = u n p := by
    intro n p hp
    have hb := (hu n).2.1.1 p hp
    rw [abs_le] at hb
    show max (-C) (min C (g n p)) = u n p
    rw [← hgEq n hp, min_eq_right hb.2, max_eq_right hb.1]
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hRK : rectangle a b T ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let H : ℕ → BoundedContinuousFunction K ℝ := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun p => h n p.1, (hhL n).continuous.comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction K ℝ) := {F | LipschitzWith L F ∧ ∀ p, F p ∈ Icc (-C) C}
  have hHA : ∀ n, H n ∈ A := fun n =>
    ⟨LipschitzWith.of_dist_le_mul fun p q => (hhL n).dist_le_mul p.1 q.1,
      fun p => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hAc : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc A (fun F p hF => hF.2 p)
      (LipschitzWith.uniformEquicontinuous _ L (fun F => F.2.1)).equicontinuous
  obtain ⟨F, -, φ, hφ, hlim⟩ := hAc.tendsto_subseq (fun n => subset_closure (hHA n))
  let v : ℝ × ℝ → ℝ := fun p => if hp : p ∈ K then F ⟨p, hp⟩ else 0
  have hd : Tendsto (fun n => dist (H (φ n)) F) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hpt : ∀ n, ∀ p ∈ rectangle a b T, |u (φ n) p - v p| ≤ dist (H (φ n)) F := by
    intro n p hp
    have := BoundedContinuousFunction.dist_coe_le_dist (f := H (φ n)) (g := F) ⟨p, hRK hp⟩
    rw [Real.dist_eq] at this
    have e1 : H (φ n) ⟨p, hRK hp⟩ = u (φ n) p := hhEq _ p hp
    have e2 : v p = F ⟨p, hRK hp⟩ := dif_pos (hRK hp)
    rw [e2, ← e1]
    exact this
  have hconv : ∀ p ∈ rectangle a b T, Tendsto (fun n => u (φ n) p) atTop (𝓝 (v p)) := by
    intro p hp
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hd)
    rw [Real.dist_eq]; exact hpt n p hp
  have hvB : holderBound a b T σ (σ / 2) C v := by
    refine ⟨fun p hp => le_of_tendsto' (hconv p hp).abs (fun n => (hu (φ n)).2.1.1 p hp),
      fun x hx y hy t ht => le_of_tendsto' ((hconv _ ⟨hx, ht⟩).sub (hconv _ ⟨hy, ht⟩)).abs
        (fun n => (hu (φ n)).2.1.2.1 x hx y hy t ht),
      fun x hx t ht s hs => le_of_tendsto' ((hconv _ ⟨hx, ht⟩).sub (hconv _ ⟨hx, hs⟩)).abs
        (fun n => (hu (φ n)).2.1.2.2 x hx t ht s hs)⟩
  have hvx : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      |v (x, t) - v (y, t)| ≤ C * |x - y| := fun x hx y hy t ht =>
    le_of_tendsto' ((hconv _ ⟨hx, ht⟩).sub (hconv _ ⟨hy, ht⟩)).abs
      (fun n => lip_x (hu (φ n)) hx hy ht)
  have hvt : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      |v (x, t) - v (x, s)| ≤ C * |t - s| := fun x hx t ht s hs =>
    le_of_tendsto' ((hconv _ ⟨hx, ht⟩).sub (hconv _ ⟨hx, hs⟩)).abs
      (fun n => lip_t (hu (φ n)) hx ht hs)
  refine ⟨φ, v, hφ, ⟨C, hC, hvB⟩, ?_⟩
  intro ε hε
  have hrp : ∀ θ : ℝ, 0 < θ → θ < 1 →
      Tendsto (fun n => (2 * dist (H (φ n)) F) ^ (1 - θ) * (2 * C) ^ θ) atTop (𝓝 0) := by
    intro θ h0 h1
    have hc : Continuous (fun d : ℝ => (2 * d) ^ (1 - θ) * (2 * C) ^ θ) :=
      ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by linarith))).mul
        continuous_const
    have := (hc.tendsto 0).comp hd
    rw [mul_zero, Real.zero_rpow (by linarith), zero_mul] at this
    exact this
  have e0 := hd.eventually (gt_mem_nhds hε)
  have e1 := (hrp σ hσ0 hσ1).eventually (gt_mem_nhds hε)
  have e2 := (hrp (σ / 2) (by linarith) (by linarith)).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (e0.and (e1.and e2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hN n hn
  refine ⟨fun p hp => (hpt n p hp).trans h0.le, ?_, ?_⟩
  · intro x hx y hy t ht
    show |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤ ε * |x - y| ^ σ
    have hX : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤
        (2 * dist (H (φ n)) F) ^ (1 - σ) * (2 * C * |x - y|) ^ σ := by
      apply interp (abs_nonneg _) _ _ hσ0.le hσ1.le
      · calc _ ≤ |u (φ n) (x, t) - v (x, t)| + |u (φ n) (y, t) - v (y, t)| := abs_sub_le' _ _
          _ ≤ dist (H (φ n)) F + dist (H (φ n)) F :=
            add_le_add (hpt n _ ⟨hx, ht⟩) (hpt n _ ⟨hy, ht⟩)
          _ = 2 * dist (H (φ n)) F := by ring
      · calc _ = |(u (φ n) (x, t) - u (φ n) (y, t)) - (v (x, t) - v (y, t))| := by ring_nf
          _ ≤ |u (φ n) (x, t) - u (φ n) (y, t)| + |v (x, t) - v (y, t)| := abs_sub_le' _ _
          _ ≤ C * |x - y| + C * |x - y| :=
            add_le_add (lip_x (hu _) hx hy ht) (hvx x hx y hy t ht)
          _ = 2 * C * |x - y| := by ring
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← mul_assoc] at hX
    exact hX.trans (mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg (abs_nonneg _) _))
  · intro x hx t ht s hs
    show |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤ ε * |t - s| ^ (σ / 2)
    have hX : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤
        (2 * dist (H (φ n)) F) ^ (1 - σ / 2) * (2 * C * |t - s|) ^ (σ / 2) := by
      apply interp (abs_nonneg _) _ _ (by linarith) (by linarith)
      · calc _ ≤ |u (φ n) (x, t) - v (x, t)| + |u (φ n) (x, s) - v (x, s)| := abs_sub_le' _ _
          _ ≤ dist (H (φ n)) F + dist (H (φ n)) F :=
            add_le_add (hpt n _ ⟨hx, ht⟩) (hpt n _ ⟨hx, hs⟩)
          _ = 2 * dist (H (φ n)) F := by ring
      · calc _ = |(u (φ n) (x, t) - u (φ n) (x, s)) - (v (x, t) - v (x, s))| := by ring_nf
          _ ≤ |u (φ n) (x, t) - u (φ n) (x, s)| + |v (x, t) - v (x, s)| := abs_sub_le' _ _
          _ ≤ C * |t - s| + C * |t - s| :=
            add_le_add (lip_t (hu _) hx ht hs) (hvt x hx t ht s hs)
          _ = 2 * C * |t - s| := by ring
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← mul_assoc] at hX
    exact hX.trans (mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg (abs_nonneg _) _))

end OMA.P_mo_314696

theorem OMA.solution : type_of% @OMA.S_mo_314696.main := OMA.P_mo_314696.main'
