import OMAStatements.S_mo_480418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480418.main := by
  refine ⟨?_, fun n => ?_⟩
  · intro n hn
    interval_cases n <;> decide +kernel
  · have hD : ∀ f, f ∈ OMA.S_mo_480418.Dset n ↔
        ((∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f i ≤ f j) := by
      intro f; simp [OMA.S_mo_480418.Dset]
    have Psup : ∀ ⦃s t : Fin n → Fin n⦄, s ∈ OMA.S_mo_480418.Dset n → t ∈ OMA.S_mo_480418.Dset n →
        s ⊔ t ∈ OMA.S_mo_480418.Dset n := by
      intro s t hs ht
      rw [hD] at *
      refine ⟨fun i => le_sup_of_le_left (hs.1 i), fun i j hij hj => ?_⟩
      rcases le_total (s i) (t i) with h | h
      · rw [Pi.sup_apply, sup_eq_right.2 h] at hj
        have := ht.2 i j hij hj
        simp only [Pi.sup_apply, sup_eq_right.2 h]
        exact le_sup_of_le_right this
      · rw [Pi.sup_apply, sup_eq_left.2 h] at hj
        have := hs.2 i j hij hj
        simp only [Pi.sup_apply, sup_eq_left.2 h]
        exact le_sup_of_le_left this
    have Pinf : ∀ ⦃s t : Fin n → Fin n⦄, s ∈ OMA.S_mo_480418.Dset n → t ∈ OMA.S_mo_480418.Dset n →
        s ⊓ t ∈ OMA.S_mo_480418.Dset n := by
      intro s t hs ht
      rw [hD] at *
      refine ⟨fun i => le_inf (hs.1 i) (ht.1 i), fun i j hij hj => ?_⟩
      simp only [Pi.inf_apply] at hj ⊢
      exact le_inf (inf_le_of_left_le (hs.2 i j hij (hj.trans inf_le_left)))
        (inf_le_of_right_le (ht.2 i j hij (hj.trans inf_le_right)))
    refine ⟨Subtype.distribLattice Psup Pinf, fun f g => ?_⟩
    exact Iff.rfl
