import OMAStatements.S_mo_281713
import Mathlib

namespace H281713
open OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator

lemma one_nonneg' {n : ℕ} : (0 : Mat n) ≤ 1 := by
  simpa using star_mul_self_nonneg (1 : Mat n)
lemma pow_nonneg' {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (k : ℕ) : 0 ≤ A ^ k := by
  open scoped ComplexOrder in
  rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
  exact hA.pow k

lemma key {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (hn : ‖A‖ < 1) (t : ℕ) :
    1 ≤ partialSum A t ∧ partialSum A t ≤ totalSum A ∧
      (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ partialSum A t := by
  have hs : Summable (fun k => A ^ k) := summable_geometric_of_norm_lt_one hn
  have hpow : ∀ k, 0 ≤ A ^ k := fun k => pow_nonneg' A hA k
  have hsplit := hs.sum_add_tsum_nat_add (t + 1)
  have h1 : ∑' i : ℕ, A ^ (i + (t + 1)) = A ^ (t + 1) * totalSum A := by
    simp_rw [add_comm _ (t + 1), pow_add]
    rw [hs.tsum_mul_left]
    rfl
  have h2 : ∑' i : ℕ, A ^ (i + (t + 1)) = totalSum A * A ^ (t + 1) := by
    simp_rw [pow_add]
    rw [hs.tsum_mul_right]
    rfl
  have hT : 0 ≤ totalSum A := tsum_nonneg hpow
  have hcomm : Commute (A ^ (t + 1)) (totalSum A) := by
    unfold Commute SemiconjBy; rw [← h1, ← h2]
  have hST : totalSum A = partialSum A t + A ^ (t + 1) * totalSum A := by
    rw [← h1]; exact hsplit.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold partialSum
    rw [Finset.sum_range_succ', pow_zero]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hpow _)
  · rw [hST]; exact le_add_of_nonneg_right (Commute.mul_nonneg (hpow _) hT hcomm)
  · have hle : A ^ (t + 1) ≤ (‖A‖ ^ (t + 1)) • (1 : Mat n) := by
      have := IsSelfAdjoint.le_algebraMap_norm_self (a := A ^ (t + 1)) (IsSelfAdjoint.of_nonneg (hpow _))
      rw [Algebra.algebraMap_eq_smul_one] at this
      refine this.trans ?_
      have h3 : ‖A ^ (t + 1)‖ ≤ ‖A‖ ^ (t + 1) := norm_pow_le' A (Nat.succ_pos t)
      rw [← sub_nonneg, ← sub_smul]
      exact smul_nonneg (sub_nonneg.mpr h3) one_nonneg'
    have : 0 ≤ ((‖A‖ ^ (t + 1)) • (1 : Mat n) - A ^ (t + 1)) * totalSum A := by
      apply Commute.mul_nonneg (sub_nonneg.mpr hle) hT
      exact (Commute.smul_left (Commute.one_left _) _).sub_left hcomm
    rw [sub_mul, smul_mul_assoc, one_mul, sub_nonneg] at this
    rw [eq_sub_of_add_eq hST.symm]
    rw [sub_smul, one_smul]
    exact sub_le_sub_left this _

lemma isLeast_scales {n : ℕ} {X Y : Mat n} (hX : 0 ≤ X) (hY : 1 ≤ Y) :
    IsLeast (scales X Y) (gamma X Y) := by
  have hne : (scales X Y).Nonempty := by
    refine ⟨max 1 ‖X‖, le_max_left _ _, ?_⟩
    have h0 := IsSelfAdjoint.le_algebraMap_norm_self (a := X) (IsSelfAdjoint.of_nonneg hX)
    rw [Algebra.algebraMap_eq_smul_one] at h0
    refine h0.trans ?_
    calc ‖X‖ • (1 : Mat n) ≤ (max 1 ‖X‖) • (1 : Mat n) := by
          rw [← sub_nonneg, ← sub_smul]
          exact smul_nonneg (sub_nonneg.mpr (le_max_right _ _)) one_nonneg'
      _ ≤ (max 1 ‖X‖) • Y := smul_le_smul_of_nonneg_left hY (by positivity)
  have hbdd : BddBelow (scales X Y) := ⟨1, fun c hc => hc.1⟩
  have hcl : IsClosed (scales X Y) := by
    have : scales X Y = Set.Ici 1 ∩ (fun c : ℝ => c • Y) ⁻¹' Set.Ici X := by
      ext c; simp [scales]
    rw [this]
    exact isClosed_Ici.inter (isClosed_Ici.preimage (continuous_id.smul continuous_const))
  exact ⟨hcl.csInf_mem hne hbdd, fun c hc => csInf_le hbdd hc⟩

theorem sol : ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
    ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
    (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
    ∀ t : ℕ,
      let g := gamma (partialSum A t) (partialSum B t)
      let gTop := gamma (totalSum A) (totalSum B)
      IsLeast (scales (partialSum A t) (partialSum B t)) g ∧
      IsLeast (scales (totalSum A) (totalSum B)) gTop ∧
      (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := by
  intro n A B ε hA hB hnA hnB _ _ _ _ t g gTop
  obtain ⟨hA1, hA2, hA3⟩ := key A hA hnA t
  obtain ⟨hB1, hB2, hB3⟩ := key B hB hnB t
  have hL1 : IsLeast (scales (partialSum A t) (partialSum B t)) g :=
    isLeast_scales (le_trans one_nonneg' hA1) hB1
  have hL2 : IsLeast (scales (totalSum A) (totalSum B)) gTop :=
    isLeast_scales (le_trans one_nonneg' (hA1.trans hA2)) (hB1.trans hB2)
  have ha0 : 0 ≤ ‖A‖ ^ (t + 1) := by positivity
  have hb0 : 0 ≤ ‖B‖ ^ (t + 1) := by positivity
  have ha1 : ‖A‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hnA (Nat.succ_ne_zero t)
  have hb1 : ‖B‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hnB (Nat.succ_ne_zero t)
  have hapos : 0 < 1 - ‖A‖ ^ (t + 1) := by linarith
  have hbpos : 0 < 1 - ‖B‖ ^ (t + 1) := by linarith
  obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hL1
  obtain ⟨⟨hG1, hG2⟩, hG3⟩ := hL2
  refine ⟨⟨⟨hg1, hg2⟩, hg3⟩, ⟨⟨hG1, hG2⟩, hG3⟩, ?_, ?_⟩
  · have hmem : g / (1 - ‖A‖ ^ (t + 1)) ∈ scales (totalSum A) (totalSum B) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hapos]; linarith
      · have e1 : totalSum A = (1 / (1 - ‖A‖ ^ (t + 1))) • ((1 - ‖A‖ ^ (t + 1)) • totalSum A) := by
          rw [smul_smul, one_div, inv_mul_cancel₀ hapos.ne', one_smul]
        have e2 : (g / (1 - ‖A‖ ^ (t + 1))) • totalSum B =
            (1 / (1 - ‖A‖ ^ (t + 1))) • (g • totalSum B) := by
          rw [smul_smul]; congr 1; ring
        rw [e2]; conv_lhs => rw [e1]
        apply smul_le_smul_of_nonneg_left _ (by positivity)
        exact hA3.trans (hg2.trans (smul_le_smul_of_nonneg_left hB2 (by linarith)))
    have := hG3 hmem
    rwa [le_div_iff₀ hapos, mul_comm] at this
  · apply hg3
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hbpos]; nlinarith
    · have e2 : (gTop / (1 - ‖B‖ ^ (t + 1))) • partialSum B t =
            gTop • ((1 / (1 - ‖B‖ ^ (t + 1))) • partialSum B t) := by
          rw [smul_smul]; congr 1; ring
      have e3 : totalSum B ≤ (1 / (1 - ‖B‖ ^ (t + 1))) • partialSum B t := by
        have := smul_le_smul_of_nonneg_left hB3 (le_of_lt (one_div_pos.mpr hbpos))
        rwa [smul_smul, one_div, inv_mul_cancel₀ hbpos.ne', one_smul, ← one_div] at this
      rw [e2]
      exact hA2.trans (hG2.trans (smul_le_smul_of_nonneg_left e3 (by linarith)))

end H281713

theorem OMA.solution : type_of% @OMA.S_mo_281713.main := H281713.sol
