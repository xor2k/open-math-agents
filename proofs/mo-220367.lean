import OMAStatements.S_mo_220367
import Mathlib




namespace H220367

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma centered {n : ℕ} (hn : 1 ≤ n) (a : Fin n → E) (v : E) :
    ∑ i, ‖a i - v‖ ^ 2 = ∑ i, ‖a i - (n : ℝ)⁻¹ • ∑ j, a j‖ ^ 2 +
      (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j, a j - v‖ ^ 2 := by
  set m := (n : ℝ)⁻¹ • ∑ j, a j
  have hsum : ∑ i, (a i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [m, smul_smul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul, sub_self]
  have : ∀ i, ‖a i - v‖ ^ 2 = ‖a i - m‖ ^ 2 + 2 * inner ℝ (a i - m) (m - v) + ‖m - v‖ ^ 2 := by
    intro i
    rw [show a i - v = (a i - m) + (m - v) by abel]
    exact norm_add_sq_real _ _
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left]
  simp

lemma proj (W : Submodule ℝ E) [W.HasOrthogonalProjection] (a v : E) (hv : v ∈ W) :
    ‖a - v‖ ^ 2 = ‖W.starProjection a - v‖ ^ 2 + ‖Wᗮ.starProjection a‖ ^ 2 := by
  have h : a - v = (W.starProjection a - v) + Wᗮ.starProjection a := by
    have := W.starProjection_add_starProjection_orthogonal a
    nth_rw 1 [← this]; abel
  rw [h, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real]
  apply Submodule.inner_right_of_mem_orthogonal
  · exact W.sub_mem (W.starProjection_apply_mem a) hv
  · exact Wᗮ.starProjection_apply_mem a

open OMA.S_mo_220367 in
lemma key1 {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3)
    (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  have h1 := centered hn (fun i => q i - R (p i)) v
  have hm : (n : ℝ)⁻¹ • ∑ j, (q j - R (p j)) = centroid q - R (centroid p) := by
    simp [centroid, Finset.sum_sub_distrib, map_sum, smul_sub, map_smul]
  rw [hm, proj W _ v hv] at h1
  unfold cost rotCost
  rw [h1]
  have : ∀ i, q i - R (p i) - (centroid q - R (centroid p)) = q i - centroid q - R (p i - centroid p) := by
    intro i; rw [map_sub]; abel
  simp_rw [this]
  ring

open OMA.S_mo_220367 in
lemma part1 : ∀ (n : ℕ), 1 ≤ n → ∀ (p q : Fin n → E3) (G : Set (E3 →ₗ[ℝ] E3)) (W : Submodule ℝ E3),
      ∀ R ∈ G, ∀ v ∈ W,
        ((∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
          (v = W.starProjection (centroid q - R (centroid p)) ∧
            ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R')) := by
  intro n hn p q G W R hR v hv
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have k := fun R' v' hv' => key1 hn p q W R' v' hv'
  constructor
  · intro h
    have h0 := h R hR _ (W.starProjection_apply_mem (centroid q - R (centroid p)))
    rw [k R v hv, k R _ (W.starProjection_apply_mem _), sub_self, norm_zero] at h0
    have : ‖W.starProjection (centroid q - R (centroid p)) - v‖ = 0 := by
      have h3 : (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 ≤ 0 := by
        linarith
      have h4 := nonpos_of_mul_nonpos_right h3 hn'
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h4 (sq_nonneg _))
    refine ⟨(sub_eq_zero.mp (norm_eq_zero.mp this)).symm, fun R' hR' => ?_⟩
    have h2 := h R' hR' _ (W.starProjection_apply_mem (centroid q - R' (centroid p)))
    rw [k R v hv, k R' _ (W.starProjection_apply_mem _), sub_self, norm_zero] at h2
    nlinarith [norm_nonneg (W.starProjection (centroid q - R (centroid p)) - v)]
  · rintro ⟨rfl, h⟩ R' hR' v' hv'
    rw [k R _ hv, k R' v' hv', sub_self, norm_zero]
    nlinarith [h R' hR', norm_nonneg (W.starProjection (centroid q - R' (centroid p)) - v')]


lemma trig (C S θ : ℝ) :
    (∀ θ' : ℝ, Real.cos θ' * C + Real.sin θ' * S ≤ Real.cos θ * C + Real.sin θ * S) ↔
      ((C, S) ≠ (0, 0) → ∃ k : ℤ, θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) +
        (k : ℝ) * (2 * Real.pi)) := by
  set z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I
  set a := Complex.arg z
  have hC : ‖z‖ * Real.cos a = C := by rw [Complex.norm_mul_cos_arg]; simp [z]
  have hS : ‖z‖ * Real.sin a = S := by rw [Complex.norm_mul_sin_arg]; simp [z]
  have hf : ∀ t, Real.cos t * C + Real.sin t * S = ‖z‖ * Real.cos (t - a) := by
    intro t; rw [Real.cos_sub, ← hC, ← hS]; ring
  simp_rw [hf]
  by_cases h0 : (C, S) = (0, 0)
  · simp only [Prod.mk.injEq] at h0
    have : ‖z‖ = 0 := by simp [z, h0.1, h0.2]
    simp [this, h0]
  have hz : 0 < ‖z‖ := by
    rcases lt_or_eq_of_le (norm_nonneg z) with h | h
    · exact h
    · exfalso; apply h0
      have : z = 0 := norm_eq_zero.mp h.symm
      have h1 := congrArg Complex.re this; have h2 := congrArg Complex.im this
      simp [z] at h1 h2; simp [h1, h2]
  simp only [ne_eq, h0, not_false_eq_true, true_implies]
  constructor
  · intro h
    have := h a
    rw [sub_self, Real.cos_zero, mul_one] at this
    have h1 : Real.cos (θ - a) = 1 := by
      have := Real.cos_le_one (θ - a)
      nlinarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
    exact ⟨n, by linarith⟩
  · rintro ⟨k, hk⟩ θ'
    have : Real.cos (θ - a) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
    rw [this]
    nlinarith [Real.cos_le_one (θ' - a)]

open OMA.S_mo_220367

noncomputable def L (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext i; fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [rotZ] <;> ring

lemma L_apply (θ : ℝ) (x : E3) : L θ x = rotZ θ x := rfl

lemma inner_rot (θ : ℝ) (u y : E3) : inner ℝ u (rotZ θ y) = inner ℝ (rotZ (-θ) u) y := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, rotZ, Real.cos_neg, Real.sin_neg]
  simp
  ring

lemma comm (W : Submodule ℝ E3) (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal' (z := rotZ θ (Wᗮ.starProjection x))
  · exact hW θ _ (W.starProjection_apply_mem x)
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_rot]
    exact Submodule.inner_right_of_mem_orthogonal (hW _ u hu) (Wᗮ.starProjection_apply_mem x)
  · rw [← L_apply, ← L_apply, ← L_apply, ← map_add, W.starProjection_add_starProjection_orthogonal]

lemma rotCost_eq {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    rotCost W p q (L θ) = (∑ i, ((shifted W q i 0) ^ 2 + (shifted W q i 1) ^ 2 +
      (shifted W p i 0) ^ 2 + (shifted W p i 1) ^ 2 + (shifted W q i 2 - shifted W p i 2) ^ 2))
      - 2 * (Real.cos θ * sumC W p q + Real.sin θ * sumS W p q) := by
  have h := key1 hn p q W (L θ) _ (W.starProjection_apply_mem (centroid q - L θ (centroid p)))
  rw [sub_self, norm_zero] at h
  have h2 : rotCost W p q (L θ) = cost p q (rotZ θ)
      (W.starProjection (centroid q - rotZ θ (centroid p))) := by
    show rotCost W p q (L θ) = cost p q (L θ) (W.starProjection (centroid q - L θ (centroid p)))
    rw [h]; simp
  rw [h2]
  unfold cost
  have e : ∀ i, q i - rotZ θ (p i) - W.starProjection (centroid q - rotZ θ (centroid p)) =
      shifted W q i - rotZ θ (shifted W p i) := by
    intro i
    rw [map_sub, comm W hW, shifted, shifted, ← L_apply, ← L_apply, ← L_apply, map_sub]
    abel
  simp_rw [e]
  unfold sumC sumS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, rotZ, PiLp.sub_apply]
  simp
  linear_combination ((shifted W p i 0) ^ 2 + (shifted W p i 1) ^ 2) * Real.sin_sq_add_cos_sq θ


lemma part2 : ∀ (n : ℕ), 1 ≤ n → ∀ (p q : Fin n → E3) (W : Submodule ℝ E3),
      (∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) →
      ∀ (θ : ℝ) (v : E3), v ∈ W →
        ((∀ (θ' : ℝ), ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
          (v = W.starProjection (centroid q - rotZ θ (centroid p)) ∧
            ((sumC W p q, sumS W p q) ≠ (0, 0) →
              ∃ k : ℤ, θ = Complex.arg ((sumC W p q : ℂ) + (sumS W p q : ℂ) * Complex.I) +
                (k : ℝ) * (2 * Real.pi)))) := by
  intro n hn p q W hW θ v hv
  have h1 := part1 n hn p q (Set.range L) W (L θ) ⟨θ, rfl⟩ v hv
  have e1 : (∀ (θ' : ℝ), ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
      (∀ R' ∈ Set.range L, ∀ v' ∈ W, cost p q (L θ) v ≤ cost p q R' v') := by
    constructor
    · rintro h _ ⟨θ', rfl⟩ v' hv'; exact h θ' v' hv'
    · intro h θ' v' hv'; exact h (L θ') ⟨θ', rfl⟩ v' hv'
  rw [e1, h1, ← trig]
  apply and_congr Iff.rfl
  constructor
  · intro h θ'
    have := h (L θ') ⟨θ', rfl⟩
    rw [rotCost_eq hn p q W hW, rotCost_eq hn p q W hW] at this
    linarith
  · rintro h _ ⟨θ', rfl⟩
    rw [rotCost_eq hn p q W hW, rotCost_eq hn p q W hW]
    linarith [h θ']

end H220367

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := ⟨H220367.part1, H220367.part2⟩
