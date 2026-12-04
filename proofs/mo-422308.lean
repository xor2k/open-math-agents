import OMAStatements.S_mo_422308

open OMA.S_mo_422308
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hunit hff htt I instFintype instDecidableEq F hFP
  have hfalse : C.dim false = 1 := by
    rw [← hunit, C.dim_unit]
  have heq : C.dim true ^ 2 = 1 + C.dim true := by
    have h := C.dim_mul true true
    rw [Fintype.sum_bool, hff, htt, hfalse] at h
    norm_num at h
    nlinarith only [h]
  have hfpc : FPDim C = 2 + C.dim true := by
    unfold FPDim
    rw [Fintype.sum_bool, hfalse, heq]
    ring
  have ht1 : 1 < C.dim true := by
    by_contra! ht
    have h := le_antisymm ht (C.dim_ge_one true)
    rw [h] at heq
    norm_num at heq
  have ht2 : C.dim true < 2 := by
    nlinarith only [heq, sq_nonneg (C.dim true - 2)]
  have hFPgt : 3 < FPDim F := by linarith only [hFP, hfpc, ht1]
  have hFPlt : FPDim F < 4 := by linarith only [hFP, hfpc, ht2]
  have hpow (j : I) : 1 ≤ F.dim j ^ 2 := by
    nlinarith only [F.dim_ge_one j, sq_nonneg (F.dim j - 1)]
  have hcard_le_sum (s : Finset I) : (s.card : ℝ) ≤ ∑ j ∈ s, F.dim j ^ 2 := by
    calc
      (s.card : ℝ) = ∑ _j ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hpow j
  have hcardlt : (Finset.univ : Finset I).card < 4 := by
    have h : ((Finset.univ : Finset I).card : ℝ) < 4 :=
      (hcard_le_sum Finset.univ).trans_lt hFPlt
    exact_mod_cast h
  have hcard : (Finset.univ : Finset I).card ≤ 2 := by
    by_contra! h
    have hthree : (Finset.univ : Finset I).card = 3 := by omega
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset I) F.dim
      ⟨F.unit, Finset.mem_univ _⟩
    have hErase : ((Finset.univ : Finset I).erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), hthree]
    have hrem := hcard_le_sum ((Finset.univ : Finset I).erase i)
    rw [hErase] at hrem
    norm_num at hrem
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset I))
      (f := fun j => F.dim j ^ 2) (Finset.mem_univ i)
    have hsq_lt : F.dim i ^ 2 < 2 := by
      unfold FPDim at hFPlt
      linarith only [hFPlt, hsplit, hrem]
    have hsum_le : (∑ k : I, (F.mul i i k : ℝ)) ≤ F.dim i ^ 2 := by
      rw [pow_two, ← F.dim_mul]
      exact Finset.sum_le_sum fun k _ =>
        le_mul_of_one_le_right (Nat.cast_nonneg _) (F.dim_ge_one k)
    have hnlt : (∑ k : I, F.mul i i k) < 2 := by
      exact_mod_cast hsum_le.trans_lt hsq_lt
    have hsum_one : (∑ k : I, (F.mul i i k : ℝ)) ≤ 1 := by
      exact_mod_cast (show (∑ k : I, F.mul i i k) ≤ 1 by omega)
    have hmul : F.dim i ^ 2 ≤ (∑ k : I, (F.mul i i k : ℝ)) * F.dim i := by
      rw [pow_two, ← F.dim_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hi k hk) (Nat.cast_nonneg _)
    have hsq_le : F.dim i ^ 2 ≤ F.dim i := by
      simpa using hmul.trans
        (mul_le_mul_of_nonneg_right hsum_one (zero_le_one.trans (F.dim_ge_one i)))
    have hd : F.dim i ≤ 1 := by
      nlinarith only [hsq_le, sq_nonneg (F.dim i - 1)]
    have hall (j : I) : F.dim j = 1 :=
      le_antisymm ((hi j (Finset.mem_univ j)).trans hd) (F.dim_ge_one j)
    have hFP_three : FPDim F = 3 := by
      simp [FPDim, hall, hthree]
    linarith only [hFPgt, hFP_three]
  intro S hu _ _
  by_cases hS : S = {F.unit}
  · exact Or.inl hS
  right
  have hsub : {F.unit} ⊆ S := Finset.singleton_subset_iff.mpr hu
  have hcS : 2 ≤ S.card := by
    by_contra! h
    apply hS
    exact (Finset.eq_of_subset_of_card_le hsub
      (by simpa using (show S.card ≤ 1 by omega))).symm
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (hcard.trans hcS)
