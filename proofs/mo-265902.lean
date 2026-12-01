import OMAStatements.S_mo_265902

open Filter InnerProductSpace OMA.S_mo_265902
open scoped ComplexInnerProductSpace ENNReal Topology

namespace OMA.S_mo_265902

private noncomputable def cutoff (N : ℕ) (x : H) : H :=
  ∑ i ∈ Finset.range N, lp.single 2 i (x i)

-- adapted from `cut_coord` in proofs/mo-324669.lean
private lemma cutoff_coord (N : ℕ) (x : H) (n : ℕ) :
    cutoff N x n = if n < N then x n else 0 := by
  change lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ => ℂ) 2 n (cutoff N x) = _
  rw [cutoff, map_sum]
  simp only [lp.evalₗ_apply, lp.single_apply, Finset.sum_pi_single, Finset.mem_range]

-- adapted from `cut_bound` in proofs/mo-324669.lean
private lemma cutoff_norm_le (N : ℕ) (x : H) : ‖cutoff N x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [cutoff_coord]
  split_ifs <;> simp

private lemma cutoff_error_norm_le (N : ℕ) (x : H) : ‖x - cutoff N x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [lp.coeFn_sub, Pi.sub_apply, cutoff_coord]
  split_ifs <;> simp

-- adapted from `cut_strong` in proofs/mo-324669.lean
private lemma cutoff_tendsto (x : H) : Tendsto (fun N => cutoff N x) atTop (𝓝 x) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

private lemma multiplier_contraction {A : Operator} {a : ℕ → ℂ} (ha : IsMultiplier A a)
    (h₁ : ∀ n, ‖a n‖ ≤ 1) (x : H) : ‖A x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [ha, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (h₁ n) (norm_nonneg (x n))

private lemma multiplier_norm_le {A : Operator} {a : ℕ → ℂ} {N : ℕ} {δ : ℝ}
    (ha : IsMultiplier A a) (h₁ : ∀ n, ‖a n‖ ≤ 1) (hδ : 0 ≤ δ)
    (hN : ∀ n < N, ‖a n‖ ≤ δ) (x : H) :
    ‖A x‖ ≤ δ * ‖x‖ + ‖x - cutoff N x‖ := by
  have hcut : ‖A (cutoff N x)‖ ≤ ‖(δ : ℂ) • cutoff N x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    rw [ha, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ,
      norm_mul, cutoff_coord]
    split_ifs with hn
    · exact mul_le_mul_of_nonneg_right (hN n hn) (norm_nonneg (x n))
    · simp
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ] at hcut
  calc
    ‖A x‖ = ‖A (cutoff N x) + A (x - cutoff N x)‖ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖A (cutoff N x)‖ + ‖A (x - cutoff N x)‖ := norm_add_le _ _
    _ ≤ δ * ‖x‖ + ‖x - cutoff N x‖ :=
      add_le_add (hcut.trans (mul_le_mul_of_nonneg_left (cutoff_norm_le N x) hδ))
        (multiplier_contraction ha h₁ _)

-- adapted from `inner_e_left` in proofs/mo-156621.lean
private lemma inner_basis_left (n : ℕ) (x : H) :
    ⟪lp.single 2 n (1 : ℂ), x⟫_ℂ = x n := by
  simp [lp.inner_single_left]

private lemma adjoint_multiplier {A : Operator} {a : ℕ → ℂ} (ha : IsMultiplier A a) :
    IsMultiplier A.adjoint (fun n => star (a n)) := by
  intro x n
  have hb : A (lp.single 2 n (1 : ℂ)) = a n • lp.single 2 n (1 : ℂ) := by
    ext k
    rw [ha, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    split_ifs with hk
    · subst k
      rfl
    · simp
  rw [← inner_basis_left n (A.adjoint x), ContinuousLinearMap.adjoint_inner_right,
    hb, inner_smul_left, inner_basis_left]
  rfl

private lemma summable_weighted_norm {u v w : ℕ → H}
    (hs : Summable (fun j => ‖u j‖ * ‖v j‖)) (hw : ∀ j, ‖w j‖ ≤ ‖u j‖) :
    Summable (fun j => ‖w j‖ * ‖v j‖) :=
  hs.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg (w j)) (norm_nonneg (v j)))
    (fun j => mul_le_mul_of_nonneg_right (hw j) (norm_nonneg _))

private noncomputable def tailCost (u v : ℕ → H) (N : ℕ) : ℝ :=
  ∑' j, ‖u j - cutoff N (u j)‖ * ‖v j‖

private lemma tail_cost_tendsto {u v : ℕ → H}
    (hs : Summable (fun j => ‖u j‖ * ‖v j‖)) :
    Tendsto (tailCost u v) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun N j => ‖u j - cutoff N (u j)‖ * ‖v j‖)
    (g := fun _ => 0) hs
  simp only [tsum_zero] at h
  apply h
  · intro j
    have ht : Tendsto (fun N => u j - cutoff N (u j)) atTop (𝓝 (u j - u j)) :=
      tendsto_const_nhds.sub (cutoff_tendsto (u j))
    simpa only [sub_self, norm_zero, zero_mul] using ht.norm.mul_const ‖v j‖
  · exact Eventually.of_forall fun N j => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (cutoff_error_norm_le N (u j)) (norm_nonneg _)

private lemma multiplier_cost_le {A : Operator} {a : ℕ → ℂ} {N : ℕ} {δ : ℝ}
    {u v : ℕ → H} (ha : IsMultiplier A a) (h₁ : ∀ n, ‖a n‖ ≤ 1)
    (hδ : 0 ≤ δ) (hN : ∀ n < N, ‖a n‖ ≤ δ)
    (hs : Summable (fun j => ‖u j‖ * ‖v j‖))
    (hm : Summable (fun j => ‖A (u j)‖ * ‖v j‖)) :
    (∑' j, ‖A (u j)‖ * ‖v j‖) ≤ δ * (∑' j, ‖u j‖ * ‖v j‖) + tailCost u v N := by
  have htail := summable_weighted_norm hs (fun j => cutoff_error_norm_le N (u j))
  have hscaled := hs.mul_left δ
  calc
    _ ≤ ∑' j, (δ * (‖u j‖ * ‖v j‖) + ‖u j - cutoff N (u j)‖ * ‖v j‖) :=
      hm.tsum_le_tsum (fun j => by
        rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (multiplier_norm_le ha h₁ hδ hN (u j)) (norm_nonneg _))
        (hscaled.add htail)
    _ = _ := by rw [hscaled.tsum_add htail, tsum_mul_left, tailCost]

private lemma nuclear_cost_nonneg {T : Operator} (s : NuclearSeries T) : 0 ≤ s.cost :=
  tsum_nonneg (fun j => mul_nonneg (norm_nonneg (s.left j)) (norm_nonneg (s.right j)))

private lemma traceNorm_le_cost {T : Operator} (s : NuclearSeries T) : traceNorm T ≤ s.cost :=
  csInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact nuclear_cost_nonneg r⟩ ⟨s, rfl⟩

end OMA.S_mo_265902

theorem OMA.solution : type_of% @OMA.S_mo_265902.main := by
  intro T hT ε hε
  obtain ⟨s⟩ := hT
  have hs := s.summable_cost
  have hs' : Summable (fun j => ‖s.right j‖ * ‖s.left j‖) := by
    simpa only [mul_comm] using hs
  obtain ⟨N, htL, htR⟩ :=
    (((tail_cost_tendsto hs).eventually_lt_const (half_pos hε)).and
      ((tail_cost_tendsto hs').eventually_lt_const (half_pos hε))).exists
  have hcost := nuclear_cost_nonneg s
  let δ := (ε / 2) / (s.cost + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  have hδcost : δ * s.cost < ε / 2 := calc
    _ < δ * (s.cost + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨N, δ, hδ, ?_⟩
  intro A a ha h₁ hN
  have ha' := adjoint_multiplier ha
  have h₁' (n : ℕ) : ‖star (a n)‖ ≤ 1 := by simpa only [norm_star] using h₁ n
  have hN' (n : ℕ) (hn : n < N) : ‖star (a n)‖ ≤ δ := by
    simpa only [norm_star] using hN n hn
  have hmL := summable_weighted_norm hs (fun j => multiplier_contraction ha h₁ (s.left j))
  have hmR := summable_weighted_norm hs' (fun j => multiplier_contraction ha' h₁' (s.right j))
  let L : NuclearSeries (A ∘L T) :=
    { left := fun j => A (s.left j)
      right := s.right
      summable_cost := hmL
      sum_eq := by
        simpa only [ContinuousLinearMap.compL_apply, comp_rankOne] using
          s.sum_eq.mapL (ContinuousLinearMap.compL ℂ H H H A) }
  let R : NuclearSeries (T ∘L A) :=
    { left := s.left
      right := fun j => A.adjoint (s.right j)
      summable_cost := by simpa only [mul_comm] using hmR
      sum_eq := by
        simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, rankOne_comp]
          using s.sum_eq.mapL ((ContinuousLinearMap.compL ℂ H H H).flip A) }
  have hL : L.cost ≤ δ * s.cost + tailCost s.left s.right N :=
    multiplier_cost_le ha h₁ hδ.le hN hs hmL
  have hR : R.cost ≤ δ * s.cost + tailCost s.right s.left N := by
    simpa only [NuclearSeries.cost, R, mul_comm ‖s.left _‖] using
      multiplier_cost_le ha' h₁' hδ.le hN' hs' hmR
  exact ⟨⟨L⟩, ⟨R⟩,
    (traceNorm_le_cost L).trans_lt (hL.trans_lt (by linarith)),
    (traceNorm_le_cost R).trans_lt (hR.trans_lt (by linarith))⟩
