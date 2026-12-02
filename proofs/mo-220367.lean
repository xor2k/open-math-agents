import OMAStatements.S_mo_220367

open OMA.S_mo_220367
open scoped RealInnerProductSpace

namespace OMA.ConstrainedOrientation

private lemma sum_centered {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    ∑ i, (x i - centroid x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib]
  simp [centroid, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn']

private lemma sum_norm_add_sq {n : ℕ} (x : Fin n → E3) (d : E3)
    (hx : ∑ i, x i = 0) :
    (∑ i, ‖x i + d‖ ^ 2) = (∑ i, ‖x i‖ ^ 2) + (n : ℝ) * ‖d‖ ^ 2 := by
  simp_rw [norm_add_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hx]
  simp

/-- The centered residuals sum to zero, and the remaining residual splits orthogonally. -/
private lemma cost_split {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) {v : E3} (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  let x : Fin n → E3 := fun i => (q i - centroid q) - R (p i - centroid p)
  let d : E3 := centroid q - R (centroid p)
  have hx : ∑ i, x i = 0 := by
    dsimp [x]
    rw [Finset.sum_sub_distrib, ← map_sum, sum_centered hn, sum_centered hn, map_zero, sub_zero]
  have hproj : W.starProjection (d - v) = W.starProjection d - v := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hv]
  have horth : Wᗮ.starProjection (d - v) = Wᗮ.starProjection d := by
    rw [Submodule.starProjection_orthogonal_val, hproj, Submodule.starProjection_orthogonal_val]
    abel
  calc
    cost p q R v = ∑ i, ‖x i + (d - v)‖ ^ 2 := by
      unfold cost
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      dsimp [x, d]
      rw [map_sub]
      abel
    _ = (∑ i, ‖x i‖ ^ 2) + (n : ℝ) * ‖d - v‖ ^ 2 := sum_norm_add_sq x _ hx
    _ = _ := by
      rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (d - v) W, hproj, horth]
      change _ = (∑ i, ‖x i‖ ^ 2) + (n : ℝ) * ‖Wᗮ.starProjection d‖ ^ 2 +
        (n : ℝ) * ‖W.starProjection d - v‖ ^ 2
      ring

private lemma cost_optimal_translation {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) :
    cost p q R (W.starProjection (centroid q - R (centroid p))) = rotCost W p q R := by
  rw [cost_split hn p q W R (W.starProjection_apply_mem _)]
  simp

private lemma minimize_linear {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (G : Set (E3 →ₗ[ℝ] E3)) (W : Submodule ℝ E3)
    {R : E3 →ₗ[ℝ] E3} (hR : R ∈ G) {v : E3} (hv : v ∈ W) :
    (∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
      (v = W.starProjection (centroid q - R (centroid p)) ∧
        ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R') := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    have hle := h R hR _ (W.starProjection_apply_mem (centroid q - R (centroid p)))
    rw [cost_optimal_translation hn, cost_split hn p q W R hv] at hle
    have heq : v = W.starProjection (centroid q - R (centroid p)) := by
      by_contra hne
      have hpos : 0 < ‖W.starProjection (centroid q - R (centroid p)) - v‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      linarith [mul_pos hn' (pow_pos hpos 2)]
    refine ⟨heq, fun R' hR' => ?_⟩
    have hle' := h R' hR' _ (W.starProjection_apply_mem (centroid q - R' (centroid p)))
    simpa only [heq, cost_optimal_translation hn] using hle'
  · rintro ⟨rfl, h⟩ R' hR' v' hv'
    rw [cost_optimal_translation hn, cost_split hn p q W R' hv']
    exact (h R' hR').trans (le_add_of_nonneg_right (mul_nonneg hn'.le (sq_nonneg _)))

private lemma rotZ_apply_zero (θ : ℝ) (x : E3) :
    rotZ θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl

private lemma rotZ_apply_one (θ : ℝ) (x : E3) :
    rotZ θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

private lemma rotZ_apply_two (θ : ℝ) (x : E3) : rotZ θ x 2 = x 2 := rfl

private lemma e3_ext {x y : E3}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private noncomputable def rotZLinear (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    apply e3_ext <;>
      simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, PiLp.add_apply] <;> ring
  map_smul' c x := by
    apply e3_ext <;>
      simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, PiLp.smul_apply,
        RingHom.id_apply, smul_eq_mul] <;> ring

private lemma rotZ_neg_apply (θ : ℝ) (x : E3) : rotZ θ (rotZ (-θ) x) = x := by
  apply e3_ext
  · simp only [rotZ_apply_zero, rotZ_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * Real.sin_sq_add_cos_sq θ
  · simp only [rotZ_apply_zero, rotZ_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  · rfl

private lemma norm_rotZ_sq (θ : ℝ) (x : E3) : ‖rotZ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private noncomputable def rotZIsometry (θ : ℝ) : E3 →ₗᵢ[ℝ] E3 where
  toLinearMap := rotZLinear θ
  norm_map' x := by
    change ‖rotZ θ x‖ = ‖x‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_rotZ_sq θ x)

private lemma rotZIsometry_apply (θ : ℝ) (x : E3) :
    rotZIsometry θ x = rotZ θ x := rfl

private lemma rotZ_projection (W : Submodule ℝ E3)
    (hW : ∀ θ : ℝ, ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  have hmap : W.map (rotZIsometry θ).toLinearMap = W := by
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact hW θ w' hw'
    · intro hw
      exact ⟨rotZ (-θ) w, hW (-θ) w hw, rotZ_neg_apply θ w⟩
  have h := (rotZIsometry θ).map_starProjection W x
  simpa only [hmap, rotZIsometry_apply] using h.symm

private lemma point_cost_rotZ (θ : ℝ) (x y : E3) :
    ‖y - rotZ θ x‖ ^ 2 = (‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * (x 2 * y 2)) -
      2 * ((x 0 * y 0 + x 1 * y 1) * Real.cos θ +
        (x 0 * y 1 - x 1 * y 0) * Real.sin θ) := by
  rw [norm_sub_sq_real, norm_rotZ_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, rotZ_apply_zero, rotZ_apply_one,
    rotZ_apply_two, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- At the optimal translation the shifted point sets yield a single sinusoid in the angle. -/
private lemma rotCost_rotZ {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (hW : ∀ θ : ℝ, ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    rotCost W p q (rotZLinear θ) =
      (∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
        2 * (shifted W p i 2 * shifted W q i 2))) -
        2 * (sumC W p q * Real.cos θ + sumS W p q * Real.sin θ) := by
  rw [← cost_optimal_translation hn]
  have hres (i : Fin n) :
      q i - rotZLinear θ (p i) - W.starProjection (centroid q - rotZLinear θ (centroid p)) =
        shifted W q i - rotZLinear θ (shifted W p i) := by
    unfold shifted
    rw [map_sub, map_sub, show W.starProjection (rotZLinear θ (centroid p)) =
      rotZLinear θ (W.starProjection (centroid p)) from rotZ_projection W hW θ _]
    abel
  simp only [cost, hres]
  change (∑ i, ‖shifted W q i - rotZ θ (shifted W p i)‖ ^ 2) = _
  simp_rw [point_cost_rotZ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  rfl

private lemma maximize_sinusoid (C S θ : ℝ) :
    (∀ t : ℝ, C * Real.cos t + S * Real.sin t ≤ C * Real.cos θ + S * Real.sin θ) ↔
      ((C, S) ≠ (0, 0) → ∃ k : ℤ,
        θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi)) := by
  by_cases h : (C, S) = (0, 0)
  · have hC : C = 0 := congrArg Prod.fst h
    have hS : S = 0 := congrArg Prod.snd h
    simp [hC, hS]
  · let z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I
    have hre : z.re = C := by simp [z]
    have him : z.im = S := by simp [z]
    have hz : z ≠ 0 := by
      intro hz
      apply h
      rw [← hre, ← him, hz]
      rfl
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hc := (Complex.norm_mul_cos_arg z).trans hre
    have hs := (Complex.norm_mul_sin_arg z).trans him
    -- adapted from `angular_inner` in Erdos173.erdos_173.R1.H2.R1.H1.R1.H2.R1.H2.lean
    have hphase (t : ℝ) :
        C * Real.cos t + S * Real.sin t = ‖z‖ * Real.cos (t - z.arg) := by
      rw [Real.cos_sub]
      linear_combination -Real.cos t * hc - Real.sin t * hs
    rw [show ((C, S) ≠ (0, 0)) ↔ True from iff_true_intro h]
    simp only [true_implies, hphase]
    change (∀ t : ℝ, ‖z‖ * Real.cos (t - z.arg) ≤ ‖z‖ * Real.cos (θ - z.arg)) ↔
      ∃ k : ℤ, θ = z.arg + (k : ℝ) * (2 * Real.pi)
    rw [show (∀ t : ℝ, ‖z‖ * Real.cos (t - z.arg) ≤ ‖z‖ * Real.cos (θ - z.arg)) ↔
        Real.cos (θ - z.arg) = 1 by
      simp only [mul_le_mul_iff_right₀ hpos]
      constructor
      · intro hmax
        have hle := hmax z.arg
        rw [sub_self, Real.cos_zero] at hle
        exact le_antisymm (Real.cos_le_one _) hle
      · intro heq t
        rw [heq]
        exact Real.cos_le_one _]
    rw [Real.cos_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩

end OMA.ConstrainedOrientation

open OMA.ConstrainedOrientation

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  constructor
  · intro n hn p q G W R hR v hv
    exact minimize_linear hn p q G W hR hv
  · intro n hn p q W hW θ v hv
    change (∀ θ' : ℝ, ∀ v' ∈ W, cost p q (rotZLinear θ) v ≤ cost p q (rotZLinear θ') v') ↔ _
    have hmin := minimize_linear hn p q (Set.range rotZLinear) W
      (R := rotZLinear θ) ⟨θ, rfl⟩ hv
    simp only [Set.forall_mem_range] at hmin
    rw [hmin]
    change (v = W.starProjection (centroid q - rotZ θ (centroid p)) ∧ _) ↔ _
    simp only [rotCost_rotZ hn p q W hW, sub_le_sub_iff_left,
      mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num), maximize_sinusoid]
