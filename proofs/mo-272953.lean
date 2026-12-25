import OMAStatements.S_mo_272953
import Mathlib

namespace OMA_Helpers
open MeasureTheory ProbabilityTheory OMA.S_mo_272953
open scoped RealInnerProductSpace MatrixOrder

lemma tail_strictAnti : StrictAnti tail := by
  intro p q h
  have hd : Set.Ici p = Set.Ico p q ∪ Set.Ici q := (Set.Ico_union_Ici_eq_Ici h.le).symm
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ico p q) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, measure_lt_top _ _⟩
    have := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h0
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at this
    linarith
  unfold tail
  rw [hd, measureReal_union (by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.2 hx')) measurableSet_Ici]
  linarith

lemma sing (q : ℝ) : gaussianReal 0 1 {q} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)

lemma tail_eq (q : ℝ) : tail q = 1 - cdf (gaussianReal 0 1) q := by
  have h1 : tail q = (gaussianReal 0 1).real (Set.Ioi q) := by
    unfold tail
    rw [measureReal_def, measureReal_def, ← Set.Ioi_union_left,
      measure_union (by simp) (measurableSet_singleton q), sing, add_zero]
  rw [h1, cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma cdf_cont : Continuous (cdf (gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(cdf (gaussianReal 0 1)).mono.continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  have h := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf, sing] at h
  have h2 := ENNReal.ofReal_eq_zero.1 h.symm
  have h3 := (cdf (gaussianReal 0 1)).mono.leftLim_le (le_refl x)
  linarith

lemma tail_ex (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ∃ q, tail q = ε := by
  have := mem_range_of_exists_le_of_exists_ge cdf_cont (c := 1 - ε)
    ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_le_const (by linarith)).exists
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_le (by linarith)).exists
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by rw [tail_eq, hq]; ring⟩

lemma tail_pos (q : ℝ) : 0 < tail q :=
  lt_of_le_of_lt measureReal_nonneg (tail_strictAnti (lt_add_one q))

lemma tail_zero : tail 0 = 1 / 2 := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  have h2 : (gaussianReal 0 1).real (Set.Iic 0) = tail 0 := by
    unfold tail
    conv_rhs => rw [← neg_zero (G := ℝ), ← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x; simp
  have h3 := tail_eq 0
  rw [cdf_eq_real, h2] at h3
  linarith

lemma root_inner {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪root S x, y⟫ = ⟪x, root S y⟫ := by
  have h : IsSelfAdjoint (root S) := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  rw [← ContinuousLinearMap.adjoint_inner_right, h.adjoint_eq]

lemma std_inner {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun g => ⟪u, g⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  simpa [hu] using h

lemma prob_eq {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | b ≤ ⟪m, x⟫ + ⟪root S x, g⟫} := by
  have hm : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | b ≤ ⟪ξ, x⟫} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  unfold multivariateGaussian
  rw [map_measureReal_apply (by fun_prop) hm]
  congr 1
  ext g
  have := root_inner S g x
  unfold root at this ⊢
  simp only [Set.mem_preimage, Set.mem_setOf_eq, inner_add_left, this]
  rw [real_inner_comm g]

lemma prob_ne {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : root S x ≠ 0) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} = tail ((b - ⟪m, x⟫) / ‖root S x‖) := by
  have hN : 0 < ‖root S x‖ := norm_pos_iff.2 hx
  rw [prob_eq]
  unfold tail
  rw [← std_inner (‖root S x‖⁻¹ • root S x) (by rw [norm_smul]; simp [hN.ne']),
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext g
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ici, real_inner_smul_left]
  rw [div_le_iff₀ hN, mul_comm, mul_inv_cancel_left₀ hN.ne', sub_le_iff_le_add']

lemma feas_ne {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : root S x ≠ 0) :
    x ∈ feasible m S b (tail q) ↔ q * ‖root S x‖ ≤ b - ⟪m, x⟫ := by
  have hN : 0 < ‖root S x‖ := norm_pos_iff.2 hx
  unfold feasible
  rw [Set.mem_setOf_eq, prob_ne m S b x hx, tail_strictAnti.le_iff_ge, le_div_iff₀ hN]

lemma feas_z {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h0 : 0 ≤ ε) (h1 : ε < 1) (hx : root S x = 0) :
    x ∈ feasible m S b ε ↔ ⟪m, x⟫ < b := by
  unfold feasible
  rw [Set.mem_setOf_eq, prob_eq, hx]
  by_cases h : b ≤ ⟪m, x⟫
  · simp [h, h1.not_ge, h.not_gt]
  · simp [h, h0, not_le.1 h]

lemma conv {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b ε : ℝ)
    (h : ε < 1 / 2) : Convex ℝ (feasible m S b ε) := by
  rcases lt_trichotomy ε 0 with h0 | h0 | h0
  · have : feasible m S b ε = ∅ := by
      ext x
      simp only [feasible, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le h0 measureReal_nonneg
    rw [this]; exact convex_empty
  · subst h0
    have key : ∀ x ∈ feasible m S b 0, root S x = 0 ∧ ⟪m, x⟫ < b := by
      intro x hx
      have hr : root S x = 0 := by
        by_contra hr
        have h2 : _ ≤ (0:ℝ) := hx
        rw [prob_ne m S b x hr] at h2
        exact absurd h2 (not_le.2 (tail_pos _))
      exact ⟨hr, (feas_z m S b 0 x le_rfl one_pos hr).1 hx⟩
    rw [convex_iff_forall_pos]
    intro x hx y hy s t hs ht hst
    obtain ⟨a1, a2⟩ := key x hx
    obtain ⟨b1, b2⟩ := key y hy
    rw [feas_z m S b 0 _ le_rfl one_pos (by simp [a1, b1]), inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    have : t = 1 - s := by linarith
    subst this
    nlinarith
  · obtain ⟨q, rfl⟩ := tail_ex ε h0 (by linarith)
    have hq : 0 < q := by rw [← tail_zero] at h; exact tail_strictAnti.lt_iff_gt.1 h
    have key : ∀ x ∈ feasible m S b (tail q), q * ‖root S x‖ ≤ b - ⟪m, x⟫ ∧ ⟪m, x⟫ < b := by
      intro x hx
      by_cases hr : root S x = 0
      · have := (feas_z m S b _ x h0.le (by linarith) hr).1 hx
        exact ⟨by rw [hr]; simp; exact this.le, this⟩
      · have h3 := (feas_ne m S b q x hr).1 hx
        have := mul_pos hq (norm_pos_iff.2 hr)
        exact ⟨h3, by linarith⟩
    rw [convex_iff_forall_pos]
    intro x hx y hy s t hs ht hst
    obtain ⟨a1, a2⟩ := key x hx
    obtain ⟨b1, b2⟩ := key y hy
    have ht' : t = 1 - s := by linarith
    by_cases hr : root S (s • x + t • y) = 0
    · rw [feas_z m S b _ _ h0.le (by linarith) hr, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
      subst ht'
      nlinarith
    · rw [feas_ne m S b q _ hr, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
      have h5 : ‖root S (s • x + t • y)‖ ≤ s * ‖root S x‖ + t * ‖root S y‖ := by
        rw [map_add, map_smul, map_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
      have h6 := mul_le_mul_of_nonneg_left h5 hq.le
      have h7 := mul_le_mul_of_nonneg_left a1 hs.le
      have h8 := mul_le_mul_of_nonneg_left b1 ht.le
      have h9 : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
      linarith

lemma nonconv (ε : ℝ) (h1 : ε < 1) (h : 1 / 2 ≤ ε)
    (hc : Convex ℝ (feasible (0 : EuclideanSpace ℝ (Fin 1)) 1 0 ε)) : False := by
  have hr : ∀ x : EuclideanSpace ℝ (Fin 1), root 1 x = x := by
    intro x; simp [root]
  have hf : ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → x ∈ feasible 0 1 0 ε := by
    intro x hx
    unfold feasible
    rw [Set.mem_setOf_eq, prob_ne _ _ _ _ (by rwa [hr])]
    simpa [tail_zero] using h
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  have := hc (hf x hx) (hf (-x) (neg_ne_zero.2 hx)) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg, add_neg_cancel, feas_z _ _ _ _ _ (by linarith) h1 (map_zero _)] at this
  simp at this

end OMA_Helpers

open MeasureTheory ProbabilityTheory OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ε h0 h1
    obtain ⟨q, hq⟩ := tail_ex ε h0 h1
    exact ⟨q, hq, fun p hp => tail_strictAnti.injective (hp.trans hq.symm)⟩
  · intro n m S _ b q x hx
    exact feas_ne m S b q x hx
  · intro n m S _ b ε x h0 h1 hx
    exact feas_z m S b ε x h0 h1 hx
  · intro ε h1
    constructor
    · intro h
      by_contra hc
      exact nonconv ε h1 (not_lt.1 hc) (h 1 0 1 Matrix.PosSemidef.one 0)
    · intro h n m S _ b
      exact conv m S b ε h
  · intro n P _ b ε t x ht hi hle
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ξ => (Real.exp_pos _).le) hi 1
    rw [one_mul] at h
    refine le_trans (le_of_eq ?_) (h.trans hle)
    congr 1
    ext ξ
    simp only [Set.mem_setOf_eq, Real.one_le_exp_iff]
    rw [mul_nonneg_iff_of_pos_left ht, sub_nonneg]
