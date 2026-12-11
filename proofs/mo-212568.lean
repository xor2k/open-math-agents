import OMAStatements.S_mo_212568

namespace OMA.S_mo_212568.Helper
open OMA.S_mo_212568

theorem key (n p : ℕ) : ∀ t (c : Fin n → ℕ) (seen : Finset ℕ),
    count n p t c seen = ∑ A : Fin t → Row n,
      if (∀ j, c j + ∑ k, bit (A k) j ∉ seen ∧ ∀ k, (A k).card ≠ c j + ∑ k, bit (A k) j) ∧
        (∑ j, (c j + ∑ k, bit (A k) j)) % 2 = p then 1 else 0 := by
  intro t
  induction t with
  | zero => intro c seen; simp [count]
  | succ t ih =>
    intro c seen
    rw [count]
    rw [← (Fin.consEquiv (fun _ => Row n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [ih]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.forall_fin_succ, Finset.mem_insert, add_assoc, not_or]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => ⟨(h1 j).1.2, fun h => (h1 j).1.1 h.symm, (h1 j).2⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => ⟨⟨fun h => (h1 j).2.1 h.symm, (h1 j).1⟩, (h1 j).2.2⟩, h2⟩

end OMA.S_mo_212568.Helper

open OMA.S_mo_212568 in
theorem OMA.solution : type_of% @OMA.S_mo_212568.main := by
  intro n p
  rw [OMA.S_mo_212568.Helper.key]
  classical
  unfold tally
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  have hs : ∀ (A : Fin n → Row n), ∑ j, ∑ k, bit (A k) j = ∑ i, (A i).card := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [bit]
  have : good A p ↔ ((∀ j, 0 + ∑ k, bit (A k) j ∉ (∅ : Finset ℕ) ∧ ∀ k, (A k).card ≠ 0 + ∑ k, bit (A k) j) ∧
        (∑ j, (0 + ∑ k, bit (A k) j)) % 2 = p) := by
    simp only [zero_add, Finset.notMem_empty, not_false_eq_true, true_and, hs, good]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j k => h1 k j, h2⟩, fun ⟨h1, h2⟩ => ⟨fun k j => h1 j k, h2⟩⟩
  simp only [this]
