import OMAStatements.S_mo_63555
import Mathlib

open Matrix Finset

namespace OMA.S_mo_63555.Aux
open OMA.S_mo_63555

theorem solpre : ∀ (n : ℕ) (L J D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
    lower L → lower J → (∀ i, 0 < L i i) → (∀ i, 0 < J i i) →
    L * Lᵀ = J * Jᵀ + vecMulVec v v →
    let z := J⁻¹ *ᵥ v
    let d := fun i => L i i / J i i
    let S := L⁻¹ * D * (L⁻¹)ᵀ
    ∃ c : Fin n → ℝ,
      (∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i) ∧
      J⁻¹ * D * (J⁻¹)ᵀ = (applyUpdate d z c (applyUpdate d z c S)ᵀ)ᵀ := by
  intro n L J D v hL hJ hLd hJd hLL z d S
  -- existence of c
  have hdpos : ∀ i, 0 < d i := fun i => div_pos (hLd i) (hJd i)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := by
    let zz : ℕ → ℝ := fun m => if h : m < n then z ⟨m, h⟩ else 0
    let dd : ℕ → ℝ := fun m => if h : m < n then d ⟨m, h⟩ else 1
    let s : ℕ → ℝ := fun m => Nat.rec 0 (fun m sm => sm + (zz m * (1 - sm) / dd m) ^ 2) m
    have hs0 : s 0 = 0 := rfl
    have hsS : ∀ m, s (m + 1) = s m + (zz m * (1 - s m) / dd m) ^ 2 := fun m => rfl
    have hsum : ∀ m, ∑ k ∈ Finset.range m, (zz k * (1 - s k) / dd k) ^ 2 = s m := by
      intro m
      induction m with
      | zero => simp [hs0]
      | succ m ih => rw [Finset.sum_range_succ, ih, hsS]
    refine ⟨fun i => zz i.val * (1 - s i.val) / dd i.val, fun i => ?_⟩
    have h1 : ∑ k ∈ Iio i, (zz k.val * (1 - s k.val) / dd k.val) ^ 2 = s i.val := by
      have := Finset.sum_map (Iio i) Fin.valEmbedding (fun k : ℕ => (zz k * (1 - s k) / dd k) ^ 2)
      rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range, hsum] at this
      exact this.symm
    rw [h1]
    simp [zz, dd, i.2]
  refine ⟨c, hc, ?_⟩
  have hJdet : IsUnit J.det := by
    rw [Matrix.det_of_isLowerTriangular J hJ]
    exact (Finset.prod_pos (fun i _ => hJd i)).ne'.isUnit
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos (fun i _ => hLd i)).ne'.isUnit
  have hJJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJdet
  have hJJ' : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJdet
  have hLL' : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLL'' : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hLdet
  haveI : Invertible J := Matrix.invertibleOfIsUnitDet J hJdet
  have hJi : lower J⁻¹ := Matrix.blockTriangular_inv_of_blockTriangular hJ
  set N := J⁻¹ * L with hN
  have hNlow : ∀ i j, i < j → N i j = 0 := by
    intro i j hij
    exact (Matrix.BlockTriangular.mul hJi hL) hij
  have hdiagmul : ∀ A B : Matrix (Fin n) (Fin n) ℝ, lower A → lower B → ∀ i,
      (A * B) i i = A i i * B i i := by
    intro A B hA hB i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hB (show OrderDual.toDual i < OrderDual.toDual k from h)]; simp
      · rw [hA (show OrderDual.toDual k < OrderDual.toDual i from h)]; simp
    · simp
  have hNdiag : ∀ i, N i i = d i := by
    intro i
    have h1 := hdiagmul J⁻¹ J hJi hJ i
    rw [hJJ] at h1
    simp only [Matrix.one_apply_eq] at h1
    rw [hN, hdiagmul _ _ hJi hL]
    have : J i i ≠ 0 := (hJd i).ne'
    have h2 : J⁻¹ i i = (J i i)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left h1.symm
    rw [h2]; simp only [d]; field_simp
  have hNN : N * Nᵀ = 1 + vecMulVec z z := by
    have e1 : N * Nᵀ = J⁻¹ * (L * Lᵀ) * J⁻¹ᵀ := by
      rw [hN, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e1, hLL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    have e2 : J⁻¹ * (J * Jᵀ) * J⁻¹ᵀ = 1 := by
      have : J⁻¹ᵀ = (Jᵀ)⁻¹ := Matrix.transpose_nonsing_inv J
      have hT : IsUnit (Jᵀ).det := by rwa [Matrix.det_transpose]
      calc J⁻¹ * (J * Jᵀ) * J⁻¹ᵀ = (J⁻¹ * J) * (Jᵀ * (Jᵀ)⁻¹) := by
            rw [this]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hJJ, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
    rw [e2]
    congr 2
    rw [Matrix.vecMul_transpose]
  have hNoff : ∀ j i, j < i → N i j = z i * c j := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    intro i hji
    have e := congrFun (congrFun hNN i) j
    rw [Matrix.mul_apply] at e
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hji.ne', Matrix.vecMulVec_apply, zero_add] at e
    have e3 : ∑ k, N i k * N j k = N i j * d j + ∑ k ∈ Iio j, (z i * c k) * (z j * c k) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Iic j))]
      · rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, hNdiag]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Iio.mp hk
        rw [ih k hk' i (hk'.trans hji), ih k hk' j hk']
      · intro k _ hk
        have : j < k := by simpa using hk
        rw [hNlow j k this]; simp
    rw [e3] at e
    have e4 : ∑ k ∈ Iio j, (z i * c k) * (z j * c k) = z i * z j * ∑ k ∈ Iio j, c k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [e4] at e
    have hcj := hc j
    have hd := hdpos j
    have hcd : c j * d j = z j * (1 - ∑ k ∈ Iio j, c k ^ 2) := by
      rw [hcj]; field_simp
    have hfin : N i j * d j = (z i * c j) * d j := by
      calc N i j * d j = z i * (z j * (1 - ∑ k ∈ Iio j, c k ^ 2)) := by linarith
        _ = (z i * c j) * d j := by rw [← hcd]; ring
    exact mul_right_cancel₀ hd.ne' hfin
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i = j then d i else 0) + (if j < i then z i * c j else 0)
  have hU : U = N := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · rw [hNlow i j h]; simp [U, h.ne, not_lt.mpr h.le]
    · subst h; simp [U, hNdiag]
    · rw [hNoff j i h]; simp [U, h.ne', h]
  have hap : ∀ M, applyUpdate d z c M = U * M := by
    intro M
    ext i j
    have hUdef : ∀ i k, U i k = (if i = k then d i else 0) + (if k < i then z i * c k else 0) :=
      fun _ _ => rfl
    rw [Matrix.mul_apply]
    simp only [hUdef, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp [applyUpdate, Finset.sum_ite, Finset.filter_gt_eq_Iio, Finset.mul_sum, mul_assoc]
  have hUL : U * L⁻¹ = J⁻¹ := by
    rw [hU, hN, Matrix.mul_assoc, hLL', Matrix.mul_one]
  rw [hap, hap]
  have : (U * (U * S)ᵀ)ᵀ = (U * L⁻¹) * D * (U * L⁻¹)ᵀ := by
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, hUL]

end OMA.S_mo_63555.Aux

theorem OMA.solution : type_of% @OMA.S_mo_63555.main :=
  OMA.S_mo_63555.Aux.solpre
