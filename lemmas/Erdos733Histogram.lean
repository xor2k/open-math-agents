import Mathlib

open scoped BigOperators

namespace Erdos733Entropy

theorem histogram_count_le (bins total : ℕ) :
    {f : Fin bins → ℕ | (∑ i, f i) ≤ total}.ncard ≤ (bins + total).choose total := by
  classical
  let encode (f : {f : Fin bins → ℕ | (∑ i, f i) ≤ total}) :
      (Finset.univ : Finset (Fin (bins + 1))).finsuppAntidiag total := by
    refine ⟨Finsupp.equivFunOnFinite.symm
      (Fin.cons (total - ∑ i, f.val i) f.val), ?_⟩
    apply Finset.mem_finsuppAntidiag.mpr
    constructor
    · simp [Fin.sum_univ_succ, Nat.sub_add_cancel f.property]
    · exact Finset.subset_univ _
  have hi : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    funext i
    have hv := congrArg (fun x => x.val i.succ) h
    simpa [encode] using hv
  have hc := Nat.card_le_card_of_injective encode hi
  rw [Nat.card_eq_fintype_card (α := ↥((Finset.univ : Finset (Fin (bins + 1))).finsuppAntidiag total)), Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose] at hc
  simpa [Set.ncard, Finset.card_univ, Fintype.card_fin,
    show bins + 1 + total - 1 = bins + total by omega] using hc

end Erdos733Entropy
