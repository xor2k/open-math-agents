import OMAStatements.S_mo_450249
import Mathlib

namespace OMA.ShadowCounterexample

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

section CurveLength

variable {F : Type*} [NormedAddCommGroup F]
variable [MeasurableSpace F] [BorelSpace F]

-- adapted from `OMA.Erdos114Lemma4.hausdorffMeasure_one_image_Icc_eq_integral` in proofs/Erdos114.erdos_114.R1.H1.lean.
private lemma hausdorffMeasure_one_finite_eq_zero {s : Set F} (hs : s.Finite) :
    (μH[1] : Measure F) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure F) := Measure.nullSingletonClass_hausdorff F one_pos
  exact hs.measure_zero _

private lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → F} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure F) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → F} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure F) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : F → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure F) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure F) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure F) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- Uniform grid partition of `[a, b]` into `M` subintervals `[t_j, t_{j+1}]`. -/
private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt; push_cast; ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma gridPt_Ioo_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Ioo a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨lt_of_le_of_lt hlo hx.1, lt_of_lt_of_le hx.2 hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → F} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure F) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set F := γ '' (Finset.image (gridPt a b M) (Finset.range (M + 1)) : Set ℝ)
  have hE_zero : (μH[1] : Measure F) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure F) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j _
    have hdiff : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure F) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    calc (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure F) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hdiff
      _ ≤ (μH[1] : Measure F) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure F) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure F) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure F) (γ '' Icc a b) =
      (μH[1] : Measure F) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure F) (γ '' Icc a b)
        ≤ (μH[1] : Measure F) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure F) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure F) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

variable [NormedSpace ℝ F]

/-- Exact one-dimensional Hausdorff measure of an injective continuously differentiable curve. -/
private theorem hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → F} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure F) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _),
      intervalIntegral.integral_same, ENNReal.ofReal_zero]
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure F) (γ '' Icc a b) ∧
      (μH[1] : Measure F) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ∧
        (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - (x - y) • γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → F := fun t => γ t - t • γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => s • γ' t₀) (γ' t₀) t := by
            simpa using (hasDerivAt_id t).smul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - (x - y) • γ' t₀ := by
          simp only [g, sub_smul]; abel
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      constructor
      · have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
          (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
          exact hlb
        · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
          · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
          · rw [max_eq_right (le_of_lt hpos)]
            have hm := hmvt x hx y hy
            have htri : ‖(x - y) • γ' t₀‖ - ‖γ x - γ y‖ ≤
                ‖(γ x - γ y) - (x - y) • γ' t₀‖ := by
              have h := norm_sub_norm_le ((x - y) • γ' t₀) (γ x - γ y)
              rwa [norm_sub_rev ((x - y) • γ' t₀) (γ x - γ y)] at h
            have hnorm_eq : ‖(x - y) • γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
              rw [norm_smul]
            nlinarith
      · have hub := hausdorffMeasure_one_image_le_of_norm_le (f := γ) (s := Icc t₀ t₁)
          (c := ‖γ' t₀‖ + ε) (by positivity) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hub
          exact hub
        · have hm := hmvt x hx y hy
          have htri : ‖γ x - γ y‖ ≤ ‖(γ x - γ y) - (x - y) • γ' t₀‖ +
              ‖(x - y) • γ' t₀‖ := by
            simpa using norm_add_le ((γ x - γ y) - (x - y) • γ' t₀)
              ((x - y) • γ' t₀)
          have hnorm_eq : ‖(x - y) • γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_smul]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ∧
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        constructor <;> linarith
      constructor
      · have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1
          fun t ht => (hdiff_le t ht).1
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
      · have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const
          fun t ht => (hdiff_le t ht).2
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    constructor
    · calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
              max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).2
            have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
              le_max_right _ _
            nlinarith
        _ = ∑ j ∈ Finset.range M,
              ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
        _ ≤ ∑ j ∈ Finset.range M,
              (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).1
    · calc ∑ j ∈ Finset.range M,
              (μH[1] : Measure F) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
          ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).2
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; positivity
        _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).1
            nlinarith
  have hfin : (μH[1] : Measure F) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 one_pos).2
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hub := (happrox _ hε).2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := (happrox _ hε).1
    have htr := ENNReal.toReal_mono hfin hlb
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    rw [hcalc] at htr
    have hle_of : (∫ t in a..b, ‖γ' t‖) - η ≤ (ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - η)).toReal := by
      by_cases hneg : 0 ≤ (∫ t in a..b, ‖γ' t‖) - η
      · rw [ENNReal.toReal_ofReal hneg]
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg), ENNReal.toReal_zero]
        linarith
    linarith

end CurveLength

section Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An odd cubic perturbation of the unit ball support function. -/
private def height (e v : E) : ℝ := 1 + ⟪v, e⟫ ^ 3 / 100

private def body (e : E) : Set E :=
  {x | ∀ v : E, ‖v‖ = 1 → ⟪x, v⟫ ≤ height e v}

private def supportPoint (e v : E) : E :=
  (1 - ⟪v, e⟫ ^ 3 / 50) • v + (3 * ⟪v, e⟫ ^ 2 / 100) • e

private lemma inner_abs_le_one {e v : E} (he : ‖e‖ ≤ 1) (hv : ‖v‖ = 1) :
    |⟪v, e⟫| ≤ 1 := by
  simpa [hv] using (abs_real_inner_le_norm v e).trans (by simpa [hv] using he)

private lemma abs_cube_le_one {a : ℝ} (ha : |a| ≤ 1) : |a ^ 3| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ha

private lemma height_bounds {e v : E} (he : ‖e‖ ≤ 1) (hv : ‖v‖ = 1) :
    1 / 2 ≤ height e v ∧ height e v ≤ 2 := by
  have h := abs_le.mp (abs_cube_le_one (inner_abs_le_one he hv))
  unfold height
  constructor <;> linarith

private lemma supportPoint_self (e : E) {v : E} (hv : ‖v‖ = 1) :
    ⟪supportPoint e v, v⟫ = height e v := by
  simp only [supportPoint, height, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv, one_pow]
  rw [real_inner_comm e v]
  ring

/-- The support point in direction `w` lies strictly below every other supporting plane. -/
private lemma supportPoint_gap {e v w : E} (he : ‖e‖ ≤ 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (9 / 10 : ℝ) * (1 - ⟪w, v⟫) ≤ height e v - ⟪supportPoint e w, v⟫ := by
  let a := ⟪v, e⟫
  let b := ⟪w, e⟫
  let d := ⟪w, v⟫
  have ha := abs_le.mp (inner_abs_le_one he hv)
  have hb := abs_le.mp (inner_abs_le_one he hw)
  have hb3 := (abs_le.mp (abs_cube_le_one (inner_abs_le_one he hw))).2
  change -1 ≤ a ∧ a ≤ 1 at ha
  change -1 ≤ b ∧ b ≤ 1 at hb
  change b ^ 3 ≤ 1 at hb3
  have hd : 0 ≤ 1 - d := sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one hw hv)
  have hdiff : (a - b) ^ 2 ≤ 2 * (1 - d) := by
    have h := abs_real_inner_le_norm (v - w) e
    rw [inner_sub_left] at h
    change |a - b| ≤ ‖v - w‖ * ‖e‖ at h
    have h' : |a - b| ≤ ‖v - w‖ := h.trans (mul_le_of_le_one_right (norm_nonneg _) he)
    have h'' := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rw [sq_abs, norm_sub_sq_real, hv, hw, ← real_inner_comm v w] at h''
    change (a - b) ^ 2 ≤ 1 ^ 2 - 2 * d + 1 ^ 2 at h''
    linarith
  have hmain : (98 / 100 : ℝ) * (1 - d) ≤ (1 - b ^ 3 / 50) * (1 - d) :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have herr : -3 * (a - b) ^ 2 ≤ (a + 2 * b) * (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [ha.1, hb.1]) (sq_nonneg _)
  simp only [height, supportPoint, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm e v]
  simp only [show ⟪e, v⟫ = ⟪v, e⟫ from real_inner_comm v e]
  change (9 / 10 : ℝ) * (1 - d) ≤ 1 + a ^ 3 / 100 -
    ((1 - b ^ 3 / 50) * d + (3 * b ^ 2 / 100) * a)
  linarith only [hmain, herr, hdiff, hd]

private lemma supportPoint_mem {e v : E} (he : ‖e‖ ≤ 1) (hv : ‖v‖ = 1) :
    supportPoint e v ∈ body e := by
  intro w hw
  have hg := supportPoint_gap he hw hv
  have hd := real_inner_le_one_of_norm_eq_one hv hw
  linarith

private lemma supportPoint_inj {e v w : E} (he : ‖e‖ ≤ 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : supportPoint e v = supportPoint e w) : v = w := by
  have hg := supportPoint_gap he hv hw
  rw [← h, supportPoint_self e hv, sub_self] at hg
  have hd := norm_sub_sq_real w v
  rw [hw, hv] at hd
  have h0 : ‖w - v‖ ^ 2 ≤ 0 := by linarith
  have h1 : ‖w - v‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm

private lemma body_closed (e : E) : IsClosed (body e) := by
  have h : body e = ⋂ (v : E) (_ : ‖v‖ = 1), {x | ⟪x, v⟫ ≤ height e v} := by
    ext x
    simp [body]
  rw [h]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma body_convex (e : E) : Convex ℝ (body e) := by
  intro x hx y hy a b ha hb hab v hv
  simp only [inner_add_left, real_inner_smul_left]
  calc
    _ ≤ a * height e v + b * height e v :=
      add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha) (mul_le_mul_of_nonneg_left (hy v hv) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

private lemma body_contains_ball {e : E} (he : ‖e‖ ≤ 1) :
    Metric.ball (0 : E) (1 / 2) ⊆ body e := by
  intro x hx v hv
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hh := (height_bounds he hv).1
  have hi := real_inner_le_norm x v
  rw [hv, mul_one] at hi
  linarith

private lemma norm_inv_smul {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma inner_inv_smul_self {x : E} (hx : x ≠ 0) : ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

private lemma body_compact [ProperSpace E] {e : E} (he : ‖e‖ ≤ 1) :
    IsCompact (body e) := by
  refine (isCompact_closedBall (0 : E) 2).of_isClosed_subset (body_closed e) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hv := norm_inv_smul hx0
  exact (inner_inv_smul_self hx0 ▸ hx _ hv).trans (height_bounds he hv).2

private lemma body_interior {e : E} (he : ‖e‖ ≤ 1) : (interior (body e)).Nonempty :=
  ⟨0, (interior_mono (body_contains_ball he)) (by simp [Metric.isOpen_ball.interior_eq])⟩

private lemma eq_body_of_support [CompleteSpace E] {e : E} {C : Set E}
    (hc : IsClosed C) (hv : Convex ℝ C) (hn : C.Nonempty)
    (hle : C ⊆ body e)
    (hatt : ∀ v : E, ‖v‖ = 1 → ∃ y ∈ C, ⟪y, v⟫ = height e v) :
    C = body e := by
  refine Subset.antisymm hle fun x hx => ?_
  by_contra hnot
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv (u := x)
  have hxp : x - p ≠ 0 := fun h => hnot ((sub_eq_zero.mp h).symm ▸ hp)
  let v := ‖x - p‖⁻¹ • (x - p)
  have hnv : ‖v‖ = 1 := norm_inv_smul hxp
  obtain ⟨y, hy, heq⟩ := hatt v hnv
  have hil := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp hmin y hy
  have hyv : ⟪y - p, v⟫ ≤ 0 := by
    dsimp [v]
    rw [real_inner_smul_right, ← real_inner_comm (y - p) (x - p)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hil
  have hxv : ⟪x - p, v⟫ = ‖x - p‖ := inner_inv_smul_self hxp
  rw [inner_sub_left] at hyv hxv
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp
  have hbound := hx v hnv
  linarith

end Body

section Plane

open Complex

private def normal : ℝ → ℂ := circleMap 0 1
private def tangent (t : ℝ) : ℂ := normal t * I
private def coord (e : ℂ) (t : ℝ) : ℝ := ⟪normal t, e⟫
private def coord' (e : ℂ) (t : ℝ) : ℝ := ⟪tangent t, e⟫
private def curve (e : ℂ) (t : ℝ) : ℂ := supportPoint e (normal t)
private def speed (e : ℂ) (t : ℝ) : ℝ := 1 + (6 * coord e t * coord' e t ^ 2 - 2 * coord e t ^ 3) / 100

private lemma normal_norm (t : ℝ) : ‖normal t‖ = 1 := by simp [normal]
private lemma tangent_norm (t : ℝ) : ‖tangent t‖ = 1 := by simp [tangent, normal_norm]

private lemma normal_deriv (t : ℝ) : HasDerivAt normal (tangent t) t :=
  hasDerivAt_circleMap 0 1 t

private lemma normal_cont : Continuous normal := continuous_iff_continuousAt.mpr fun t =>
  (normal_deriv t).continuousAt

private lemma tangent_cont : Continuous tangent := normal_cont.mul continuous_const

private lemma coord_deriv (e : ℂ) (t : ℝ) : HasDerivAt (coord e) (coord' e t) t := by
  change HasDerivAt (fun s => ⟪normal s, e⟫) ⟪tangent t, e⟫ t
  simp_rw [← real_inner_comm (x := normal _) (y := e), ← real_inner_comm (x := tangent t) (y := e)]
  exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (normal_deriv t)

private lemma normal_pi (t : ℝ) : normal (t + Real.pi) = -normal t := by
  simp [normal, circleMap_zero, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

private lemma normal_image : normal '' Icc 0 (2 * Real.pi) = Metric.sphere 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    simp [normal_norm]
  · have h : normal '' Ioc 0 (2 * Real.pi) = Metric.sphere 0 1 := by
      simp [normal, image_circleMap_Ioc]
    rw [← h]
    exact image_mono Ioc_subset_Icc_self

private lemma complex_decomp {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) :
    z = ⟪v, z⟫ • v + ⟪v * I, z⟫ • (v * I) := by
  have hs : v.re ^ 2 + v.im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  apply Complex.ext <;>
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]
  · linear_combination -z.re * hs
  · linear_combination -z.im * hs

private lemma curve_deriv (e : ℂ) (t : ℝ) : HasDerivAt (curve e) (speed e t • tangent t) t := by
  let a := coord e t
  let b := coord' e t
  have hf : HasDerivAt (fun s => 1 - coord e s ^ 3 / 50) (0 - (3 * a ^ 2 * b) / 50) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (((coord_deriv e t).pow 3).div_const 50)
  have hg : HasDerivAt (fun s => 3 * coord e s ^ 2 / 100) (3 * (2 * a * b) / 100) t :=
    by simpa only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.pow_apply] using
      (((coord_deriv e t).pow 2).const_mul 3).div_const 100
  have hd := (hf.smul (normal_deriv t)).add (hg.smul_const e)
  suffices h : speed e t • tangent t =
      (0 - 3 * a ^ 2 * b / 50) • normal t + (1 - a ^ 3 / 50) • tangent t +
        (3 * (2 * a * b) / 100) • e by
    rw [h, add_comm ((0 - 3 * a ^ 2 * b / 50) • normal t)]
    exact hd
  change (1 + (6 * a * b ^ 2 - 2 * a ^ 3) / 100) • tangent t =
    (0 - 3 * a ^ 2 * b / 50) • normal t + (1 - a ^ 3 / 50) • tangent t +
      (3 * (2 * a * b) / 100) • e
  rw [show (3 * (2 * a * b) / 100) • e =
    (3 * (2 * a * b) / 100) • (a • normal t + b • tangent t) from
      congrArg ((3 * (2 * a * b) / 100) • ·) (complex_decomp (normal_norm t) e)]
  module

private lemma speed_cont (e : ℂ) : Continuous (speed e) := by
  have ha : Continuous (coord e) := normal_cont.inner continuous_const
  have hb : Continuous (coord' e) := tangent_cont.inner continuous_const
  unfold speed
  fun_prop

private lemma speed_pos {e : ℂ} (he : ‖e‖ ≤ 1) (t : ℝ) : 0 < speed e t := by
  let a := coord e t
  let b := coord' e t
  have ha : |a| ≤ 1 := inner_abs_le_one he (normal_norm t)
  have hb : |b| ≤ 1 := inner_abs_le_one he (tangent_norm t)
  have hb2 : b ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hprod : -(1 : ℝ) ≤ a * b ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg b)
    linarith
  have ha3 := (abs_le.mp (abs_cube_le_one ha)).2
  change 0 < 1 + (6 * a * b ^ 2 - 2 * a ^ 3) / 100
  linarith

/-- The speeds at opposite normals sum to twice the radius of the unperturbed circle. -/
private lemma speed_pair (e : ℂ) (t : ℝ) : speed e t + speed e (t + Real.pi) = 2 := by
  simp only [speed, coord, coord', tangent, normal_pi, neg_mul, inner_neg_left]
  ring

private lemma body_frontier_complex {e : ℂ} (he : ‖e‖ ≤ 1) :
    frontier (body e) = curve e '' Icc 0 (2 * Real.pi) := by
  rw [frontier, (body_closed e).closure_eq]
  ext x
  constructor
  · rintro ⟨hx, hxint⟩
    obtain ⟨f, hf, hs⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point (body_convex e) hxint (body_interior he)
    let w := (InnerProductSpace.toDual ℝ ℂ).symm f
    have hw : w ≠ 0 := by
      intro h
      apply hf
      simpa [w] using congrArg (InnerProductSpace.toDual ℝ ℂ) h
    let v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := norm_inv_smul hw
    have hle (z : ℂ) (hz : z ∈ body e) : ⟪z, v⟫ ≤ ⟪x, v⟫ := by
      have hf' : ∀ y : ℂ, ⟪y, w⟫ = f y := fun y =>
        (real_inner_comm w y).trans InnerProductSpace.toDual_symm_apply
      simpa only [v, real_inner_smul_right, hf'] using
        mul_le_mul_of_nonneg_left (hs z hz) (by positivity : 0 ≤ ‖w‖⁻¹)
    have hxv : ⟪x, v⟫ = height e v :=
      (hx v hv).antisymm (supportPoint_self e hv ▸ hle _ (supportPoint_mem he hv))
    obtain ⟨t, ht, htv⟩ : v ∈ normal '' Icc 0 (2 * Real.pi) := by
      rw [normal_image]
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hxv' : ⟪x, normal t⟫ = height e (normal t) := htv ▸ hxv
    have hmin : IsMinOn (fun s => height e (normal s) - ⟪x, normal s⟫) univ t := by
      intro s _
      dsimp only
      rw [hxv', sub_self]
      exact sub_nonneg.mpr (hx _ (normal_norm s))
    have hd : HasDerivAt (fun s => height e (normal s) - ⟪x, normal s⟫)
        (3 * coord e t ^ 2 * coord' e t / 100 - ⟪x, tangent t⟫) t := by
      have hlin : HasDerivAt (fun s => ⟪x, normal s⟫) ⟪x, tangent t⟫ t :=
        (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt t (normal_deriv t)
      have hpow : HasDerivAt (fun s => coord e s ^ 3 / 100)
          (3 * coord e t ^ 2 * coord' e t / 100) t :=
        ((coord_deriv e t).pow 3).div_const 100
      exact (hpow.const_add 1).sub hlin
    have htan : ⟪x, tangent t⟫ = 3 * coord e t ^ 2 * coord' e t / 100 := by
      have hz := hmin.isLocalMin (by simp : univ ∈ 𝓝 t) |>.deriv_eq_zero
      rw [hd.deriv] at hz
      linarith
    have hdecomp := complex_decomp (normal_norm t) x
    rw [show ⟪normal t, x⟫ = ⟪x, normal t⟫ from real_inner_comm x (normal t),
      show ⟪normal t * I, x⟫ = ⟪x, tangent t⟫ from real_inner_comm x (tangent t), hxv', htan] at hdecomp
    refine ⟨t, ht, ?_⟩
    rw [hdecomp]
    change (1 - coord e t ^ 3 / 50) • normal t + (3 * coord e t ^ 2 / 100) • e =
      height e (normal t) • normal t + (3 * coord e t ^ 2 * coord' e t / 100) • tangent t
    rw [show (3 * coord e t ^ 2 / 100) • e =
      (3 * coord e t ^ 2 / 100) • (coord e t • normal t + coord' e t • tangent t) from
        congrArg ((3 * coord e t ^ 2 / 100) • ·) (complex_decomp (normal_norm t) e)]
    change (1 - coord e t ^ 3 / 50) • normal t + (3 * coord e t ^ 2 / 100) •
        (coord e t • normal t + coord' e t • tangent t) =
      (1 + coord e t ^ 3 / 100) • normal t + (3 * coord e t ^ 2 * coord' e t / 100) • tangent t
    module
  · rintro ⟨t, _, rfl⟩
    refine ⟨supportPoint_mem he (normal_norm t), ?_⟩
    intro hint
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (curve e t) hint
    let y := curve e t + (δ / 2) • normal t
    have hym : y ∈ body e := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖curve e t + (δ / 2) • normal t - curve e t‖ < δ
      rw [add_sub_cancel_left, norm_smul, normal_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      linarith))
    have h := hym (normal t) (normal_norm t)
    change ⟪curve e t + (δ / 2) • normal t, normal t⟫ ≤ _ at h
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, normal_norm,
      show ⟪curve e t, normal t⟫ = height e (normal t) from supportPoint_self e (normal_norm t)] at h
    linarith

private lemma planar_perimeter {e : ℂ} (he : ‖e‖ ≤ 1) :
    (μH[1] : Measure ℂ) (frontier (body e)) = ENNReal.ofReal (2 * Real.pi) := by
  have hp := Real.pi_pos
  have hp2 : Real.pi ≤ 2 * Real.pi := by linarith
  have hder (t : ℝ) : ‖speed e t • tangent t‖ = speed e t := by
    rw [norm_smul, tangent_norm, mul_one, Real.norm_eq_abs, abs_of_pos (speed_pos he t)]
  have hcont : Continuous (fun t => speed e t • tangent t) :=
    (speed_cont e).smul tangent_cont
  have hinj (a b : ℝ) (hab : b - a < 2 * Real.pi) : InjOn (curve e) (Icc a b) := by
    intro x hx y hy h
    have hnorm := supportPoint_inj he (normal_norm x) (normal_norm y) h
    exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩) hnorm
  let S := curve e '' Icc 0 Real.pi
  let T := curve e '' Icc Real.pi (2 * Real.pi)
  have hsplit : frontier (body e) = S ∪ T := by
    rw [body_frontier_complex he, ← Icc_union_Icc_eq_Icc hp.le hp2, image_union]
  have hinter : S ∩ T ⊆ {curve e 0, curve e Real.pi} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    by_cases h0 : x = 0
    · simp [h0]
    have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    have hnorm := supportPoint_inj he (normal_norm y) (normal_norm x) h
    have hxy := eq_of_circleMap_eq one_ne_zero (abs_lt.mpr
      ⟨by linarith [hy.1, hx.2], by linarith [hy.2]⟩) hnorm
    have : x = Real.pi := le_antisymm hx.2 (hxy ▸ hy.1)
    simp [this]
  have hnull : (μH[1] : Measure ℂ) (S ∩ T) = 0 :=
    measure_mono_null hinter (hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _))
  have hc : Continuous (curve e) := continuous_iff_continuousAt.mpr fun t =>
    (curve_deriv e t).continuousAt
  have hT : MeasurableSet T := (isCompact_Icc.image hc).measurableSet
  have hSlen : (μH[1] : Measure ℂ) S = ENNReal.ofReal (∫ t in 0..Real.pi, speed e t) := by
    rw [hausdorffMeasure_one_image_Icc_eq_integral hp.le (hinj 0 Real.pi (by linarith))
      (fun t _ => curve_deriv e t) hcont.continuousOn]
    simp only [hder]
  have hTlen : (μH[1] : Measure ℂ) T = ENNReal.ofReal (∫ t in Real.pi..2 * Real.pi, speed e t) := by
    rw [hausdorffMeasure_one_image_Icc_eq_integral hp2 (hinj Real.pi (2 * Real.pi) (by linarith))
      (fun t _ => curve_deriv e t) hcont.continuousOn]
    simp only [hder]
  have hsum : (∫ t in 0..Real.pi, speed e t) + (∫ t in Real.pi..2 * Real.pi, speed e t) = 2 * Real.pi := by
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) (speed e) Real.pi
    rw [zero_add, ← two_mul] at hshift
    have hcont_shift : Continuous (fun t : ℝ => speed e (t + Real.pi)) :=
      (speed_cont e).comp (continuous_id.add continuous_const)
    rw [← hshift, ← intervalIntegral.integral_add
      ((speed_cont e).intervalIntegrable 0 Real.pi) (hcont_shift.intervalIntegrable 0 Real.pi)]
    simp [speed_pair, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsplit]
  have hadd := measure_union_add_inter S hT (μ := (μH[1] : Measure ℂ))
  rw [hnull, add_zero, hSlen, hTlen, ← ENNReal.ofReal_add, hsum] at hadd
  · exact hadd
  · exact intervalIntegral.integral_nonneg hp.le fun t _ => (speed_pos he t).le
  · exact intervalIntegral.integral_nonneg hp2 fun t _ => (speed_pos he t).le

end Plane

section Spatial

open S_mo_450249
open scoped InnerProductSpace

private lemma intrinsicFrontier_eq_of_span_top (s : Set ℂ) (hs : affineSpan ℝ s = ⊤) :
    intrinsicFrontier ℝ s = frontier s := by
  have hU : (affineSpan ℝ s : Set ℂ) = univ := by rw [hs]; rfl
  have hopen : IsOpen (affineSpan ℝ s : Set ℂ) := hU ▸ isOpen_univ
  let val : (affineSpan ℝ s : Set ℂ) → ℂ := Subtype.val
  have hpre : val ⁻¹' frontier s = frontier (val ⁻¹' s) :=
    hopen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val s
  change val '' frontier (val ⁻¹' s) = frontier s
  rw [← hpre]
  change Subtype.val '' (Subtype.val ⁻¹' frontier s : Set (affineSpan ℝ s : Set ℂ)) = frontier s
  rw [Subtype.image_preimage_coe, hU, univ_inter]

private lemma projected_body_perimeter {e u : Space} (he : ‖e‖ ≤ 1) (hu : ‖u‖ = 1) :
    shadowPerimeter (body e) u = ENNReal.ofReal (2 * Real.pi) := by
  let U : Submodule ℝ Space := ℝ ∙ u
  let P := Uᗮ
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim : Module.finrank ℝ P = 2 :=
    Submodule.finrank_orthogonal_span_singleton (n := 2) hu0
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let A : ℂ ≃ₗᵢ[ℝ] P := Complex.isometryOfOrthonormal b
  let i : ℂ →ₗᵢ[ℝ] Space := P.subtypeₗᵢ.comp A.toLinearIsometry
  let p : Space →L[ℝ] ℂ := A.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L P.orthogonalProjectionOnto
  have hnorm (x : Space) : ‖p x‖ ≤ ‖x‖ := by
    change ‖A.symm (P.orthogonalProjectionOnto x)‖ ≤ ‖x‖
    rw [A.symm.norm_map]
    exact P.norm_orthogonalProjectionOnto_apply_le x
  have hin (x : Space) (v : ℂ) : ⟪p x, v⟫ = ⟪x, i v⟫ := by
    change ⟪A.symm (P.orthogonalProjectionOnto x), v⟫ = ⟪x, (A v : Space)⟫
    conv_lhs => rw [← A.symm_apply_apply v, A.symm.inner_map_map]
    exact P.inner_orthogonalProjectionOnto_eq_of_mem_right (A v) x
  have hheight (v : ℂ) : height (p e) v = height e (i v) := by
    simp only [height, show ⟪v, p e⟫ = ⟪p e, v⟫ from real_inner_comm (p e) v,
      hin, show ⟪e, i v⟫ = ⟪i v, e⟫ from real_inner_comm (i v) e]
  have hbody : p '' body e = body (p e) := by
    apply eq_body_of_support ((body_compact he).image p.continuous).isClosed
      ((body_convex e).linear_image p.toLinearMap)
      ((body_interior he).mono interior_subset |>.image p)
    · rintro _ ⟨x, hx, rfl⟩ v hv
      rw [hin, hheight]
      exact hx (i v) (by simpa only [i.norm_map] using hv)
    · intro v hv
      have hiv : ‖i v‖ = 1 := (i.norm_map v).trans hv
      refine ⟨p (supportPoint e (i v)), ⟨_, supportPoint_mem he hiv, rfl⟩, ?_⟩
      rw [hin, hheight, supportPoint_self e hiv]
  let j := i.toAffineIsometry
  have hshadow : shadow (body e) u = j '' body (p e) := by
    rw [← hbody, image_image]
    unfold shadow
    congr 1
    funext x
    have hproj : i (p x) = Uᗮ.starProjection x := by
      have hsub : A (A.symm (P.orthogonalProjectionOnto x)) = P.orthogonalProjectionOnto x :=
        A.apply_symm_apply _
      exact congrArg (fun y : P => (y : Space)) hsub
    change x - (inner ℝ x u) • u = i (p x)
    rw [hproj, Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hu,
      real_inner_comm x u]
  have hpe := (hnorm e).trans he
  unfold shadowPerimeter
  rw [hshadow, j.intrinsicFrontier_image,
    j.isometry.hausdorffMeasure_image (Or.inl zero_le_one),
    intrinsicFrontier_eq_of_span_top _ ((body_convex (p e)).interior_nonempty_iff_affineSpan_eq_top.mp (body_interior hpe))]
  exact planar_perimeter hpe

private lemma body_not_ball {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (x : Space) (r : ℝ) : body e ≠ Metric.closedBall x r := by
  intro h
  have he' : ‖e‖ ≤ 1 := he.le
  have hr : 0 ≤ r :=
    Metric.nonempty_closedBall.mp (h ▸ (body_interior he').mono interior_subset)
  have hs (v : Space) (hv : ‖v‖ = 1) : height e v = ⟪x, v⟫ + r := by
    have h1 : x + r • v ∈ body e := by
      rw [h, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have hlo := h1 v hv
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hlo
    have h2 : supportPoint e v ∈ Metric.closedBall x r := h ▸ supportPoint_mem he' hv
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    have hup := real_inner_le_norm (supportPoint e v - x) v
    rw [inner_sub_left, supportPoint_self e hv, hv, mul_one] at hup
    exact le_antisymm (by linarith) hlo
  have hs1 := hs e he
  have hs2 := hs (-e) (by simpa using he)
  have hs3 := hs f hf
  simp only [height, real_inner_self_eq_norm_sq, he, one_pow, inner_neg_left, inner_neg_right] at hs1 hs2
  have hr1 : r = 1 := by linarith
  have hxe : ⟪x, e⟫ = 1 / 100 := by linarith
  have hfe : ⟪f, e⟫ = 0 := (real_inner_comm e f).trans hef
  have hxf : ⟪x, f⟫ = 0 := by simp [height, hfe, hr1] at hs3; linarith
  let v : Space := (3 / 5 : ℝ) • e + (4 / 5 : ℝ) • f
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      dsimp only [v]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul, norm_smul, he, hf]
      norm_num
    nlinarith [norm_nonneg v]
  have h3 := hs v hv
  simp only [v, height, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hfe, hxe, hxf, real_inner_self_eq_norm_sq, he, one_pow, hr1] at h3
  norm_num at h3

end Spatial

end

end OMA.ShadowCounterexample

open OMA.ShadowCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450249.main) := by
  intro h
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e := b 0
  let f := b 1
  have he : ‖e‖ = 1 := b.orthonormal.norm_eq_one 0
  have hf : ‖f‖ = 1 := b.orthonormal.norm_eq_one 1
  have hef : inner ℝ e f = 0 := b.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨x, r, hr⟩ := h (body e) (body_compact he.le) (body_convex e) (body_interior he.le)
    ⟨ENNReal.ofReal (2 * Real.pi), fun u hu => projected_body_perimeter he.le hu⟩
  exact body_not_ball he hf hef x r hr
