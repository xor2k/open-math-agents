import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1
import Mathlib

private lemma nonnegSubsetCount_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ManickamMiklosSinghiConjecture.nonnegSubsetCount n k (x ∘ σ) =
      ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x := by
  unfold ManickamMiklosSinghiConjecture.nonnegSubsetCount
  refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_map]
      exact hS.1
    · rw [Finset.sum_map]
      exact hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_map]
        exact hT.1
      · rw [Finset.sum_map]
        simpa [Function.comp_apply] using hT.2
    · ext i
      simp

private lemma nonnegSubsetCount_smul_pos (n k : ℕ) (x : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    ManickamMiklosSinghiConjecture.nonnegSubsetCount n k (fun i => c * x i) =
      ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x := by
  unfold ManickamMiklosSinghiConjecture.nonnegSubsetCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor <;> rintro ⟨hcard, hsum⟩ <;> refine ⟨hcard, ?_⟩
  · rw [← Finset.mul_sum] at hsum
    exact (mul_nonneg_iff_of_pos_left hc).mp hsum
  · rw [← Finset.mul_sum]
    exact mul_nonneg hc.le hsum

theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro h n k hk hn hn2 hdvd x hx
  set S_norm : ℝ := ∑ v, |x v|
  have hS_nonneg : 0 ≤ S_norm := Finset.sum_nonneg fun v _ => abs_nonneg (x v)
  by_cases hS_zero : S_norm = 0
  · have hx_zero : ∀ v, x v = 0 := by
      intro v
      have h_abs : |x v| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => abs_nonneg (x w))).mp hS_zero v
          (Finset.mem_univ v)
      exact abs_eq_zero.mp h_abs
    have hcount : ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x = n.choose k := by
      unfold ManickamMiklosSinghiConjecture.nonnegSubsetCount
      rw [Finset.filter_true_of_mem]
      · simp
      · intro S _
        simp [hx_zero]
    rw [hcount]
    calc
      (n - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) + (n - 1).choose k := Nat.le_add_right _ _
      _ = n.choose k := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [Nat.choose_succ_succ]
  · have hS_pos : 0 < S_norm := lt_of_le_of_ne hS_nonneg (Ne.symm hS_zero)
    let σ : Equiv.Perm (Fin n) := Tuple.sort x
    let y : Fin n → ℝ := fun i => S_norm⁻¹ * x (σ i)
    have hy_mono : Monotone y := fun i j hij =>
      mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) (inv_nonneg.mpr hS_nonneg)
    have hy_sum : ∑ v, y v = 0 := by
      calc
        ∑ v, y v = S_norm⁻¹ * ∑ v, x (σ v) := by simp only [y, ← Finset.mul_sum]
        _ = S_norm⁻¹ * ∑ v, x v := by rw [Equiv.sum_comp σ x]
        _ = 0 := by rw [hx, mul_zero]
    have hy_norm : ∑ v, |y v| = 1 := by
      calc
        ∑ v, |y v| = ∑ v, S_norm⁻¹ * |x (σ v)| := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_nonneg)]
        _ = S_norm⁻¹ * ∑ v, |x (σ v)| := by rw [← Finset.mul_sum]
        _ = S_norm⁻¹ * S_norm := by rw [Equiv.sum_comp σ (fun v => |x v|)]
        _ = 1 := inv_mul_cancel₀ hS_zero
    have hy_count : ManickamMiklosSinghiConjecture.nonnegSubsetCount n k y =
        ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x := by
      calc
        ManickamMiklosSinghiConjecture.nonnegSubsetCount n k y
          = ManickamMiklosSinghiConjecture.nonnegSubsetCount n k (x ∘ σ) :=
            nonnegSubsetCount_smul_pos n k (x ∘ σ) (inv_pos.mpr hS_pos)
        _ = ManickamMiklosSinghiConjecture.nonnegSubsetCount n k x :=
            nonnegSubsetCount_perm n k x σ
    rw [← hy_count]
    exact h n k hk hn hn2 hdvd y hy_mono hy_sum hy_norm
