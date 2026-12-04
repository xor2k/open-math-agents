import OMAStatements.S_mo_425515

open OMA.S_mo_425515

namespace OMA.Mo425515

def reverseUnit (𝕜 : Type) [RCLike 𝕜] (D j : ℕ) : SeqSpace 𝕜 2 :=
  lp.single 2 (D - j) (1 : 𝕜)

lemma reverseUnit_apply {𝕜 : Type} [RCLike 𝕜] (D j k : ℕ) :
    (reverseUnit 𝕜 D j) k = if k = D - j then 1 else 0 := by
  by_cases h : k = D - j
  · subst k
    simp [reverseUnit]
  · simp [reverseUnit, h]

lemma reverseSum_apply {𝕜 : Type} [RCLike 𝕜] (D : ℕ) (a : ℕ → 𝕜) (k : ℕ) :
    (∑ j ∈ Finset.range D, a j • reverseUnit 𝕜 D j) k =
      ∑ j ∈ Finset.range D, a j * (reverseUnit 𝕜 D j) k := by
  rw [lp.coeFn_sum]
  rw [Finset.sum_apply]
  rfl

lemma reverseIndex_inj (D : ℕ) :
    Set.InjOn (fun j : ℕ => D - j) (↑(Finset.range D) : Set ℕ) := by
  intro j hj l hl he
  have hj' : j < D := Finset.mem_range.mp hj
  have hl' : l < D := Finset.mem_range.mp hl
  dsimp at he
  omega

lemma norm_reverseSum {𝕜 : Type} [RCLike 𝕜] (D : ℕ) (a : ℕ → 𝕜) :
    ‖∑ j ∈ Finset.range D, a j • reverseUnit 𝕜 D j‖ ^ (2 : ENNReal).toReal =
      ∑ j ∈ Finset.range D, ‖a j‖ ^ (2 : ENNReal).toReal := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_rpow_eq_tsum hp]
  calc
    _ = ∑ k ∈ (Finset.range D).image (fun j => D - j),
        ‖(∑ j ∈ Finset.range D, a j • reverseUnit 𝕜 D j) k‖ ^ (2 : ENNReal).toReal := by
      apply tsum_eq_sum
      intro k hk
      have hz : (∑ j ∈ Finset.range D, a j • reverseUnit 𝕜 D j) k = 0 := by
        rw [reverseSum_apply]
        apply Finset.sum_eq_zero
        intro j hj
        have hne : k ≠ D - j := by
          intro h
          exact hk (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
        simp [reverseUnit_apply, hne]
      rw [hz, norm_zero, Real.zero_rpow (ne_of_gt hp)]
    _ = _ := by
      rw [Finset.sum_image (reverseIndex_inj D)]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      rw [reverseSum_apply, Finset.sum_eq_single j]
      · simp [reverseUnit_apply]
      · intro l hl hlj
        have hne : D - j ≠ D - l :=
          fun he => hlj ((reverseIndex_inj D hj hl he).symm)
        simp [reverseUnit_apply, hne]
      · exact fun h => (h hj).elim

lemma reverseSum_part_zero {𝕜 : Type} [RCLike 𝕜] (D : ℕ) (r : ℕ → ℕ)
    (c : ℕ → 𝕜) (i k : ℕ)
    (h : ∀ j ∈ Finset.range D, D - j = k → ¬ (r i ≤ j ∧ j < r (i + 1))) :
    (∑ j ∈ Finset.range D, part r c i j • reverseUnit 𝕜 D j) k = 0 := by
  rw [reverseSum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hk : k = D - j
  · simp [part, h j hj hk.symm]
  · simp [reverseUnit_apply, hk]

end OMA.Mo425515

open OMA.Mo425515

theorem OMA.solution : type_of% @OMA.S_mo_425515.main := by
  intro 𝕜 _ h
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨D, hD⟩ := h (2 : ENNReal) (by norm_num) (by simp) 2 1
    (by norm_num) (by norm_num) 2 (1 / 2) (by norm_num)
  let X := SeqSpace 𝕜 2
  let T : X ≃L[𝕜] X := ContinuousLinearEquiv.refl 𝕜 X
  have hT : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ < 2 := by
    change ‖ContinuousLinearMap.id 𝕜 X‖ * ‖ContinuousLinearMap.id 𝕜 X‖ < 2
    calc
      _ ≤ (1 : ℝ) * 1 :=
        mul_le_mul ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le
          (norm_nonneg _) zero_le_one
      _ < 2 := by norm_num
  obtain ⟨r, c, q, z, _, _, _, hnormalized, hsupport, herror⟩ :=
    hD X T hT (reverseUnit 𝕜 D) (by
      intro a
      simp only [Real.one_rpow, one_mul]
      exact ⟨(norm_reverseSum D a).symm.le, (norm_reverseSum D a).le⟩)
  let w (i : ℕ) : X := ∑ j ∈ Finset.range D, part r c i j • reverseUnit 𝕜 D j
  have impossible (i : ℕ) (hi : i < 2)
      (hdisjoint : ∀ k, w i k = 0 ∨ z i k = 0) : False := by
    let v := w i
    have hnorm : ‖v‖ ^ (2 : ENNReal).toReal = 1 :=
      (norm_reverseSum D (part r c i)).trans (hnormalized i hi)
    have hle : ‖v‖ ≤ ‖v - z i‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro k
      rcases hdisjoint k with hk | hk
      · change v k = 0 at hk
        simp [hk]
      · change ‖v k‖ ≤ ‖(v - z i) k‖
        simp [hk]
    have hsmall : ‖v‖ ≤ 1 / 2 := hle.trans (le_trans
      (Finset.single_le_sum (f := fun l => ‖w l - z l‖)
        (fun l _ => norm_nonneg _) (Finset.mem_range.mpr hi))
      herror)
    have hp : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    rw [hp, Real.rpow_two] at hnorm
    nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hsmall)]
  by_cases hcut : q 1 ≤ D - r 1
  · apply impossible 0 (by decide)
    intro k
    by_cases hk : k < q 1
    · left
      apply reverseSum_part_zero
      intro j hj he hpart
      have hj' := Finset.mem_range.mp hj
      change r 0 ≤ j ∧ j < r 1 at hpart
      omega
    · right
      exact (hsupport 0 (by decide)).2.2 k (Or.inr (Nat.le_of_not_gt hk))
  · apply impossible 1 (by decide)
    intro k
    by_cases hk : k < q 1
    · right
      exact (hsupport 1 (by decide)).2.2 k (Or.inl hk)
    · left
      apply reverseSum_part_zero
      intro j hj he hpart
      have hj' := Finset.mem_range.mp hj
      omega
