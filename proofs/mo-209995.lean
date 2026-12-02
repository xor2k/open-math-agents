import OMAStatements.S_mo_209995
import Mathlib

namespace H209995
open MeasureTheory
open scoped ENNReal BigOperators

lemma ptw1 {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (x : Ω) :
    (∑ i, (A i).indicator (fun _ => (1:ℝ≥0∞)) x) = ((OMA.S_mo_209995.hits A x).card : ℝ≥0∞) := by
  classical
  simp only [Set.indicator_apply, OMA.S_mo_209995.hits]
  rw [Finset.sum_boole]

lemma ptw2 {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (x : Ω) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (A p.1 ∩ A p.2).indicator (fun _ => (1:ℝ≥0∞)) x)
      = (((OMA.S_mo_209995.hits A x).offDiag.card : ℕ) : ℝ≥0∞) := by
  classical
  simp only [Set.indicator_apply]
  rw [Finset.sum_boole]
  congr 2
  ext p; simp [OMA.S_mo_209995.hits, Finset.mem_offDiag]; tauto
end H209995

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  classical
  intro Ω _ μ _ n k A hA α h1 h2 S
  have hS : MeasurableSet S := by
    have : S = ⋃ t : {t : Finset (Fin n) // k ≤ t.card}, ⋂ i ∈ t.1, A i := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hx
        refine ⟨⟨OMA.S_mo_209995.hits A x, hx⟩, fun i hi => ?_⟩
        simpa [OMA.S_mo_209995.hits] using hi
      · rintro ⟨⟨t, ht⟩, h⟩
        show k ≤ _
        refine le_trans ht (Finset.card_le_card fun i hi => ?_)
        simpa [OMA.S_mo_209995.hits] using h i hi
    rw [this]
    exact MeasurableSet.iUnion fun t => Finset.measurableSet_biInter _ fun i _ => hA i
  constructor
  · calc (k : ENNReal) * μ S = ∫⁻ x, S.indicator (fun _ => (k:ENNReal)) x ∂μ := by
          rw [lintegral_indicator_const hS, mul_comm]
      _ ≤ ∫⁻ x, ∑ i, (A i).indicator (fun _ => (1:ENNReal)) x ∂μ := by
          apply lintegral_mono; intro x; dsimp only
          rw [H209995.ptw1]
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]; exact_mod_cast hx
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = ∑ i, μ (A i) := by
          rw [lintegral_finsetSum _ (fun i _ => (measurable_const.indicator (hA i)))]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hA i)
      _ ≤ ∑ _i : Fin n, α := Finset.sum_le_sum fun i _ => h1 i
      _ = n * α := by simp
  · intro hk
    calc (((k * (k - 1) : ℕ)) : ENNReal) * μ S = ∫⁻ x, S.indicator (fun _ => (((k * (k - 1) : ℕ)) : ENNReal)) x ∂μ := by
          rw [lintegral_indicator_const hS, mul_comm]
      _ ≤ ∫⁻ x, ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (A p.1 ∩ A p.2).indicator (fun _ => (1:ENNReal)) x ∂μ := by
          apply lintegral_mono; intro x; dsimp only
          rw [H209995.ptw2]
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
            rw [Finset.offDiag_card, ← Nat.mul_sub_one]
            exact_mod_cast Nat.mul_le_mul hx' (Nat.sub_le_sub_right hx' 1)
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, μ (A p.1 ∩ A p.2) := by
          rw [lintegral_finsetSum _ (fun p _ => (measurable_const.indicator ((hA _).inter (hA _))))]
          exact Finset.sum_congr rfl fun p _ => lintegral_indicator_one ((hA _).inter (hA _))
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, α ^ 2 :=
          Finset.sum_le_sum fun p hp => h2 _ _ (Finset.mem_offDiag.1 hp).2.2
      _ = ((n * (n - 1) : ℕ) : ENNReal) * α ^ 2 := by
          rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul, ← Nat.mul_sub_one]; simp
