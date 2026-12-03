import OMAStatements.S_arxiv_2404_07210

open OMA.S_arxiv_2404_07210
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210.main := by
  intro ι inst layer kept c v j d a b β hd ha hβ hβ₁ hsub hcard horder hbound
  let B := layerBound a b d j
  let s : ℝ := (v : ℝ) + 1
  have hB : 0 < B := by
    have hj : 0 < max j 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right j 1)
    have hj' : 0 < ((max j 1 : ℕ) : ℝ) := by exact_mod_cast hj
    change 0 < layerBound a b d j
    unfold layerBound
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.rpow_pos_of_pos hj' _)
  have hs : 0 < s := by
    change (0 : ℝ) < (v : ℝ) + 1
    positivity
  change (∑ i ∈ layer \ kept, ‖c i‖) ≤ s ^ (1 - 1 / β) * B
  by_cases hv : layer.card ≤ v
  · have heq : kept = layer := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, min_eq_right hv]
    rw [heq, _root_.sdiff_self]
    change (∑ i ∈ (∅ : Finset ι), ‖c i‖) ≤ s ^ (1 - 1 / β) * B
    rw [Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) hB.le
  let f : ι → ℝ := fun i => ‖c i‖ ^ β
  have hkept : kept.card = v := hcard.trans (min_eq_left (le_of_not_ge hv))
  have hf (i : ι) : 0 ≤ f i := Real.rpow_nonneg (norm_nonneg (c i)) β
  have hmoment : (∑ i ∈ layer, f i) ≤ B ^ β := hbound
  have hcap (i : ι) (hi : i ∈ layer \ kept) : f i ≤ B ^ β / s := by
    obtain ⟨hil, hik⟩ := Finset.mem_sdiff.mp hi
    have hisub : insert i kept ⊆ layer := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hil
      · exact hsub hk
    have hcard_insert : (insert i kept).card = v + 1 := by
      simp [hik, hkept]
    apply (le_div_iff₀ hs).2
    calc
      f i * s = ∑ _k ∈ insert i kept, f i := by
        simpa only [Finset.sum_const, nsmul_eq_mul, hcard_insert, Nat.cast_add,
          Nat.cast_one, s] using mul_comm (f i) s
      _ ≤ ∑ k ∈ insert i kept, f k := by
        apply Finset.sum_le_sum
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_rfl
        · exact Real.rpow_le_rpow (norm_nonneg (c i)) (horder i hi k hk) hβ.le
      _ ≤ ∑ k ∈ layer, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hisub (fun k _ _ => hf k)
      _ ≤ B ^ β := hmoment
  have htail : (∑ i ∈ layer \ kept, f i) ≤ B ^ β := by
    calc
      (∑ i ∈ layer \ kept, f i) ≤ ∑ i ∈ layer, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hf i)
      _ ≤ B ^ β := hmoment
  let q : ℝ := 1 / β - 1
  have hq : 0 ≤ q := by
    change 0 ≤ 1 / β - 1
    exact sub_nonneg.mpr ((le_div_iff₀ hβ).2 (by simpa only [one_mul] using hβ₁))
  have hqsum : 1 + q = β⁻¹ := by
    change 1 + (1 / β - 1) = β⁻¹
    rw [one_div]
    ring
  have hqneg : -q = 1 - 1 / β := neg_sub _ _
  have hsplit (x : ℝ) (hx : 0 ≤ x) : x ^ β * (x ^ β) ^ q = x := by
    calc
      x ^ β * (x ^ β) ^ q = (x ^ β) ^ ((1 : ℝ) + q) := by
        rw [Real.rpow_add_of_nonneg (Real.rpow_nonneg hx β) zero_le_one hq, Real.rpow_one]
      _ = x := by rw [hqsum, Real.rpow_rpow_inv hx (ne_of_gt hβ)]
  have hcap_nonneg : 0 ≤ B ^ β / s := div_nonneg (Real.rpow_nonneg hB.le β) hs.le
  calc
    (∑ i ∈ layer \ kept, ‖c i‖) ≤
        ∑ i ∈ layer \ kept, f i * (B ^ β / s) ^ q := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        ‖c i‖ = f i * (f i) ^ q := (hsplit ‖c i‖ (norm_nonneg (c i))).symm
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf i) (hcap i hi) hq) (hf i)
    _ = (∑ i ∈ layer \ kept, f i) * (B ^ β / s) ^ q := by rw [Finset.sum_mul]
    _ ≤ B ^ β * (B ^ β / s) ^ q :=
      mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hcap_nonneg q)
    _ = s ^ (1 - 1 / β) * B := by
      rw [Real.div_rpow (Real.rpow_nonneg hB.le β) hs.le q, div_eq_mul_inv,
        ← mul_assoc, hsplit B hB.le, ← Real.rpow_neg hs.le q, hqneg]
      exact mul_comm _ _
