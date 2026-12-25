import OMAStatements.S_mo_251840
import Mathlib

open OMA.S_mo_251840

theorem OMA.solution : type_of% @OMA.S_mo_251840.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V1 V2 W1 W2 _ _ _ _ _ _ _ _ _ _ _ _ _
    have hfr : Module.finrank K (TensorProduct K (V1 →ₗ[K] V2) (W1 →ₗ[K] W2)) =
        Module.finrank K (TensorProduct K V1 W1 →ₗ[K] TensorProduct K V2 W2) := by
      simp only [Module.finrank_tensorProduct, Module.finrank_linearMap]
      ring
    exact ⟨⟨LinearEquiv.ofFinrankEq _ _ hfr⟩, hfr⟩
  · intro K G H V W _ _ _ _ _ _ _ _ _ ρ1 ρ2 g h
    let bV := Module.finBasis K V
    let bW := Module.finBasis K W
    let bVW := bV.tensorProduct bW
    change LinearMap.trace K (TensorProduct K V W) (TensorProduct.map (ρ1 g) (ρ2 h)) =
      LinearMap.trace K V (ρ1 g) * LinearMap.trace K W (ρ2 h)
    rw [LinearMap.trace_eq_matrix_trace K bVW, LinearMap.trace_eq_matrix_trace K bV,
      LinearMap.trace_eq_matrix_trace K bW]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      show bVW (i, j) = bV i ⊗ₜ[K] bW j from Module.Basis.tensorProduct_apply bV bW i j,
      TensorProduct.map_tmul]
    simp [bVW, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  · intro m n a b
    dsimp only
    intro ha hb
    have hconv : ∀ (f g : ℕ → ℤ),
        (∀ i : ℕ, m < i → f i = 0) → (∀ j : ℕ, n < j → g j = 0) →
        (∑ k ∈ Finset.range (m + n + 1), ∑ i ∈ Finset.range (k + 1), f i * g (k - i)) =
        (∑ i ∈ Finset.range (m + 1), f i) * (∑ j ∈ Finset.range (n + 1), g j) := by
      intro f g hf hg
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.range (m + 1) ×ˢ Finset.range (n + 1))
        (t := Finset.range (m + n + 1)) (g := fun p => p.1 + p.2)
        (fun p hp => by
          have := Finset.mem_product.mp hp
          have h1 := Finset.mem_range.mp this.1
          have h2 := Finset.mem_range.mp this.2
          exact Finset.mem_range.mpr (by omega))
        (fun p => f p.1 * g p.2)
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : (∑ i ∈ (Finset.range (k + 1)).filter (fun i => i ≤ m ∧ k - i ≤ n), f i * g (k - i)) =
          ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
        have hnot : ¬ (i ≤ m ∧ k - i ≤ n) := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
        by_cases h1 : i ≤ m
        · have h2 : n < k - i := by omega
          rw [hg (k - i) h2, mul_zero]
        · have h2 : m < i := by omega
          rw [hf i h2, zero_mul]
      rw [← hsub]
      refine Finset.sum_nbij' (fun i => (i, k - i)) (fun p => p.1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_filter.mp hi
        have h2 := Finset.mem_range.mp h1.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        have h3 := Finset.mem_range.mp h2.1
        have h4 := Finset.mem_range.mp h2.2
        have heq : p.1 + p.2 = k := h1.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
      · intro p hp
        have heq : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
        ext <;> dsimp only <;> omega
      · intro i _; rfl
    constructor
    · exact hconv a b ha hb
    · have h := hconv (fun i => (-1 : ℤ) ^ i * a i) (fun j => (-1 : ℤ) ^ j * b j)
        (fun i hi => by rw [ha i hi, mul_zero]) (fun j hj => by rw [hb j hj, mul_zero])
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (-1 : ℤ) ^ k = (-1 : ℤ) ^ i * (-1 : ℤ) ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hik]
      rw [hpow]; ring
