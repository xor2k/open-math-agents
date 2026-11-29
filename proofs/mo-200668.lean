import OMAStatements.S_mo_200668
import Mathlib

namespace OMA.P200668

open scoped Pointwise

/-- Signs can be chosen so that the signed sum is at least as long as the root of the sum of
squares. -/
theorem exists_signs {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : ι → V) (s : Finset ι) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∑ i ∈ s, ‖b i‖ ^ 2 ≤ ‖∑ i ∈ s, ε i • b i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih
    set w : V := ∑ i ∈ s, ε i • b i with hw
    have key : ∀ δ : ℝ, (δ = 1 ∨ δ = -1) → 0 ≤ δ * inner ℝ (b a) w →
        ∃ ε' : ι → ℝ, (∀ i, ε' i = 1 ∨ ε' i = -1) ∧
          ∑ i ∈ insert a s, ‖b i‖ ^ 2 ≤ ‖∑ i ∈ insert a s, ε' i • b i‖ ^ 2 := by
      intro δ hδ hpos
      refine ⟨Function.update ε a δ, ?_, ?_⟩
      · intro i
        by_cases hi : i = a
        · subst hi; simpa using hδ
        · simpa [Function.update_of_ne hi] using hε i
      · have hsum : ∑ i ∈ s, Function.update ε a δ i • b i = w := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have : i ≠ a := fun h => ha (h ▸ hi)
          rw [Function.update_of_ne this]
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hsum, Function.update_self,
          norm_add_sq_real, norm_smul, inner_smul_left]
        have hδ2 : ‖δ‖ = 1 := by rcases hδ with h | h <;> simp [h]
        rw [hδ2]
        simp only [conj_trivial, one_mul]
        linarith
    by_cases hs : 0 ≤ inner ℝ (b a) w
    · exact key 1 (Or.inl rfl) (by simpa using hs)
    · exact key (-1) (Or.inr rfl) (by push_neg at hs; linarith)

/-- The cube. -/
def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| ≤ 1}

theorem coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem cube_convex (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i
  have h2 := hy i
  have : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [this]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

theorem cube_closed (n : ℕ) : IsClosed (cube n) := by
  have : cube n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ 1} := by
    ext x; simp [cube]
  rw [this]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => |x i| :=
    continuous_abs.comp ((EuclideanSpace.proj i).continuous)
  exact isClosed_le hc continuous_const

theorem cube_bounded (n : ℕ) : Bornology.IsBounded (cube n) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := Real.sqrt n)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hx i
        rw [Real.norm_eq_abs]
        have h0 := abs_nonneg (x i)
        nlinarith
    _ = n := by simp

theorem cube_interior (n : ℕ) : (interior (cube n)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) ?_
  intro x hx i
  rw [mem_ball_zero_iff] at hx
  exact (coord_le_norm x i).trans hx.le

end OMA.P200668

open OMA.P200668 in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  intro n
  refine ⟨cube n, cube_convex n, ?_, ?_, cube_interior n, ?_⟩
  · intro x hx i
    simpa using hx i
  · exact Metric.isCompact_of_isClosed_isBounded (cube_closed n) (cube_bounded n)
  intro S T c hc h1 h2
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun j => EuclideanSpace.single j 1 with he
  set u : Fin n → EuclideanSpace ℝ (Fin n) := fun j => S.symm (T (e j)) with hu
  -- each `u j` has norm at least one
  have hu1 : ∀ j, 1 ≤ ‖u j‖ := by
    intro j
    have hne : u j ≠ 0 := by
      intro h0
      have h3 : T (e j) = 0 := by
        have := congrArg S h0
        simpa [hu] using this
      have h4 : e j = 0 := by
        have := congrArg T.symm h3
        simpa using this
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x j) h4
      simp [he] at this
    have hpos : 0 < ‖u j‖ := norm_pos_iff.mpr hne
    have hy : (‖u j‖⁻¹ • u j) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨k, hk, hTk⟩ := h1 ⟨_, hy, rfl⟩
    have hk2 : k = ‖u j‖⁻¹ • e j := by
      apply T.injective
      rw [hTk, map_smul, map_smul]
      simp [hu]
    have hkj := hk j
    rw [hk2] at hkj
    have : (‖u j‖⁻¹ • e j) j = ‖u j‖⁻¹ := by simp [he]
    rw [this, abs_of_pos (inv_pos.mpr hpos)] at hkj
    exact (inv_le_one₀ hpos).mp hkj
  obtain ⟨ε, hε, hsum⟩ := exists_signs u Finset.univ
  set x : EuclideanSpace ℝ (Fin n) := ∑ j, ε j • e j with hx
  have hxK : x ∈ cube n := by
    intro i
    have : x i = ε i := by
      simp [hx, he, Pi.single_apply]
    rw [this]
    rcases hε i with h | h <;> simp [h]
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := h2 ⟨x, hxK, rfl⟩
  have hz' : c • S w = T x := hz
  have hsw : ∑ j, ε j • u j = c • w := by
    have h5 : S.symm (T x) = ∑ j, ε j • u j := by
      simp [hx, hu, map_sum]
    rw [← h5, ← hz']
    simp
  have hwn : ‖w‖ ≤ 1 := by simpa using hw
  have hnorm : ‖∑ j, ε j • u j‖ ≤ c := by
    rw [hsw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    calc c * ‖w‖ ≤ c * 1 := by gcongr
      _ = c := mul_one c
  have hn : (n : ℝ) ≤ ∑ j : Fin n, ‖u j‖ ^ 2 := by
    calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin n, ‖u j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := hu1 j
        nlinarith
  rw [Real.sqrt_le_left hc]
  have h0 : 0 ≤ ‖∑ j, ε j • u j‖ := norm_nonneg _
  nlinarith
