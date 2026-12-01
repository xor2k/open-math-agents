import OMAStatements.S_mo_105792

namespace OMA.Mo105792

open Filter Topology
open scoped ENNReal

noncomputable section

private abbrev H := lp (fun _ : ℕ => ℂ) 2

private def weight (i : ℕ) : ℂ := 4 ^ i

private def selected (n : ℕ) : ℕ := (Nat.unpair n).1

private theorem selected_ne (n : ℕ) : selected n ≠ n + 1 :=
  Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.unpair_left_le n))

/-- At stage `n`, exchange the selected coordinate and coordinate `n + 1`,
with the same real weight in both directions. -/
private def swapMap (n : ℕ) : H →ₗ[ℂ] H :=
  weight (selected n) •
    ((lp.lsingle (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) 2 (selected n)).comp
        (lp.evalₗ (fun _ : ℕ => ℂ) 2 (n + 1)) +
      (lp.lsingle (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) 2 (n + 1)).comp
        (lp.evalₗ (fun _ : ℕ => ℂ) 2 (selected n)))

private theorem swapMap_apply (n : ℕ) (x : H) :
    swapMap n x = lp.single 2 (selected n) (weight (selected n) * x (n + 1)) +
      lp.single 2 (n + 1) (weight (selected n) * x (selected n)) := by
  simp [swapMap, smul_add, ← lp.single_smul, smul_eq_mul]

private def A (n : ℕ) : H →ₗ.[ℂ] H := (swapMap n).toPMap ⊤

private theorem A_symmetric (n : ℕ) : (A n).IsFormalAdjoint (A n) := by
  intro x y
  change inner ℂ (swapMap n x) (y : H) = inner ℂ (x : H) (swapMap n y)
  simp only [swapMap_apply, inner_add_left, inner_add_right, lp.inner_single_left,
    lp.inner_single_right, RCLike.inner_apply, weight, map_mul, map_pow, map_ofNat]
  ring

private theorem coords_tendsto_zero (x : H) : Tendsto (fun i : ℕ => x i) atTop (𝓝 0) := by
  have hs : Summable (fun i : ℕ => ‖x i‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_natCast] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht := hs.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp ht

private theorem moving_coord_zero {u : ℕ → H} {x : H}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => u n (n + 1)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => u n (n + 1) - x (n + 1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖u n - x‖)
    · intro n
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u n - x) (n + 1)
    · exact tendsto_iff_norm_sub_tendsto_zero.mp hu
  simpa using hd.add ((coords_tendsto_zero x).comp (tendsto_add_atTop_nat 1))

private theorem weak_bounded {z : ℕ → H} {y : H}
    (h : ∀ v : H, Tendsto (fun n => inner ℂ v (z n)) atTop (𝓝 (inner ℂ v y))) :
    ∃ C : ℝ, ∀ n, ‖z n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun n => InnerProductSpace.toDual ℂ H (z n)) fun v => by
      obtain ⟨C, hC⟩ := (h v).norm.bddAbove_range
      refine ⟨C, fun n => ?_⟩
      simpa only [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm (𝕜 := ℂ) (z n) v,
        Complex.norm_conj] using hC (Set.mem_range_self n)
  exact ⟨C, fun n => by simpa only [LinearIsometryEquiv.norm_map] using hC n⟩

/-- The subspace on which the weighted coordinates are bounded. -/
private def domain : Submodule ℂ H where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖weight i * x i‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun i => ?_⟩
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hC i) (hD i))
  smul_mem' := by
    rintro c x ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun i => ?_⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (weight i), norm_mul]
    simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c)

private theorem single_mem_domain (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ domain := by
  refine ⟨‖weight i * a‖, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self]
  · simpa only [lp.single_apply, Pi.single_eq_of_ne h, mul_zero, norm_zero] using
      norm_nonneg (weight i * a)

private def truncate (x : H) (n : ℕ) : H :=
  ∑ i ∈ Finset.range n, lp.single 2 i (x i)

private theorem truncate_mem_domain (x : H) (n : ℕ) : truncate x n ∈ domain :=
  Submodule.sum_mem domain fun i _ => single_mem_domain i (x i)

private theorem truncate_tendsto (x : H) : Tendsto (truncate x) atTop (𝓝 x) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

private theorem domain_dense : Dense (domain : Set H) := by
  intro x
  exact mem_closure_of_tendsto (truncate_tendsto x)
    (Eventually.of_forall (truncate_mem_domain x))

private def B : H →ₗ.[ℂ] H := (0 : H →ₗ[ℂ] H).toPMap domain

private theorem mem_B_graph (p : H × H) :
    p ∈ (B.graph : Set (H × H)) ↔ p.1 ∈ domain ∧ p.2 = 0 := by
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨hx ▸ x.property, hy.symm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨p.1, hx⟩, rfl, hy.symm⟩

private theorem swapMap_moving (n : ℕ) (x : H) :
    swapMap n x (n + 1) = weight (selected n) * x (selected n) := by
  rw [swapMap_apply, lp.coeFn_add, Pi.add_apply,
    lp.single_apply_ne 2 (selected n) _ (selected_ne n).symm, lp.single_apply_self, zero_add]

private theorem weakGraph_subset :
    S_mo_105792.weakGraph A ⊆ (B.graph : Set (H × H)) := by
  intro p hp
  rcases hp with ⟨u, hu, hw⟩
  let z : ℕ → H := fun n => swapMap n (u n)
  change ∀ v : H, Tendsto (fun n => inner ℂ v (z n)) atTop (𝓝 (inner ℂ v p.2)) at hw
  obtain ⟨C, hC⟩ := weak_bounded hw
  rw [mem_B_graph]
  constructor
  · -- The subsequence with indices `Nat.pair i k` always selects coordinate `i`.
    refine ⟨C, fun i => ?_⟩
    have hpair : Tendsto (Nat.pair i) atTop atTop :=
      tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id
    have heval : Tendsto (fun n => (u n : H) i) atTop (𝓝 (p.1 i)) :=
      ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).continuous.tendsto p.1).comp hu
    have ht : Tendsto (fun k => weight i * (u (Nat.pair i k) : H) i) atTop
        (𝓝 (weight i * p.1 i)) := tendsto_const_nhds.mul (heval.comp hpair)
    apply le_of_tendsto ht.norm
    apply Eventually.of_forall
    intro k
    have h := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (z (Nat.pair i k)) (Nat.pair i k + 1)).trans (hC (Nat.pair i k))
    simpa [z, swapMap_moving, selected, Nat.unpair_pair] using h
  · apply lp.ext
    funext i
    change p.2 i = 0
    have hy : Tendsto (fun n => z n i) atTop (𝓝 (p.2 i)) := by
      simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
        using hw (lp.single 2 i 1)
    have hsmall : Tendsto (fun n => weight i * (u n : H) (n + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (moving_coord_zero hu)
    refine tendsto_nhds_unique hy ?_
    apply squeeze_zero_norm' (a := fun n => ‖weight i * (u n : H) (n + 1)‖)
    · filter_upwards [eventually_ge_atTop i] with n hn
      have hi : i ≠ n + 1 := by omega
      simp only [z, swapMap_apply, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne 2 _ _ hi,
        add_zero]
      by_cases h : i = selected n
      · simp [h]
      · simpa only [lp.single_apply, Pi.single_eq_of_ne h, norm_zero] using
          norm_nonneg (weight i * (u n : H) (n + 1))
    · exact hsmall.norm.trans_eq (by simp)

private theorem B_graph_subset :
    (B.graph : Set (H × H)) ⊆ S_mo_105792.weakGraph A := by
  rintro ⟨x, y⟩ hp
  rcases (mem_B_graph (x, y)).mp hp with ⟨hx, rfl⟩
  obtain ⟨C, hC⟩ := hx
  -- Deleting the moving coordinate leaves a single bounded output spike.
  let u : ℕ → H := fun n => x - lp.single 2 (n + 1) (x (n + 1))
  have htail := (coords_tendsto_zero x).comp (tendsto_add_atTop_nat 1)
  have hsingle : Tendsto (fun n => lp.single 2 (n + 1) (x (n + 1)) : ℕ → H) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Function.comp_def] using htail.norm
  have hu : Tendsto u atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsingle
  refine ⟨fun n => ⟨u n, Submodule.mem_top⟩, hu, fun v => ?_⟩
  have hswap (n : ℕ) :
      swapMap n (u n) = lp.single 2 (n + 1) (weight (selected n) * x (selected n)) := by
    rw [swapMap_apply]
    simp [u, lp.single_apply, selected_ne n]
  change Tendsto (fun n => inner ℂ v (swapMap n (u n))) atTop (𝓝 (inner ℂ v 0))
  simp only [hswap, lp.inner_single_right, RCLike.inner_apply, inner_zero_right]
  apply squeeze_zero_norm (a := fun n => C * ‖v (n + 1)‖)
  · intro n
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hC (selected n)) (norm_nonneg _)
  · simpa only [Function.comp_def, norm_zero, mul_zero] using
      tendsto_const_nhds.mul (((coords_tendsto_zero v).comp (tendsto_add_atTop_nat 1)).norm)

private def geometric : H := ⟨fun i => (1 / 2 : ℂ) ^ i, by
  change Memℓp (E := fun _ : ℕ => ℂ) (fun i => (1 / 2 : ℂ) ^ i) 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
  simp only [norm_pow, hnorm, ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (fun i : ℕ => ((1 / 2 : ℝ) ^ i) ^ 2) = fun i => (1 / 4 : ℝ) ^ i by
    funext i
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num]
  exact summable_geometric_of_norm_lt_one (by norm_num)⟩

private theorem geometric_not_mem : geometric ∉ domain := by
  rintro ⟨C, hC⟩
  have hweight (i : ℕ) : ‖weight i * geometric i‖ = (2 : ℝ) ^ i := by
    change ‖(4 : ℂ) ^ i * (1 / 2 : ℂ) ^ i‖ = _
    rw [← mul_pow, show (4 : ℂ) * (1 / 2) = 2 by norm_num]
    norm_num [norm_pow]
  exact not_bddAbove_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)) ⟨C, by
      rintro _ ⟨i, rfl⟩
      change (2 : ℝ) ^ i ≤ C
      rw [← hweight]
      exact hC i⟩

private theorem B_not_closed : ¬ B.IsClosed := by
  intro hc
  change IsClosed (B.graph : Set (H × H)) at hc
  have hp := hc.mem_of_tendsto ((truncate_tendsto geometric).prodMk_nhds
    (tendsto_const_nhds (x := (0 : H)))) (Eventually.of_forall fun n =>
      (mem_B_graph (truncate geometric n, 0)).mpr ⟨truncate_mem_domain geometric n, rfl⟩)
  exact geometric_not_mem ((mem_B_graph (geometric, 0)).mp hp).1

end
end OMA.Mo105792

theorem OMA.solution : type_of% @OMA.S_mo_105792.main := by
  open OMA.Mo105792 in
  refine ⟨H, inferInstance, inferInstance, inferInstance, A, B, ?_, domain_dense,
    Set.Subset.antisymm weakGraph_subset B_graph_subset, B_not_closed⟩
  intro n
  exact ⟨by simp [A], A_symmetric n⟩
