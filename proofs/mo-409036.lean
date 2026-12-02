import OMAStatements.S_mo_409036
import Mathlib

namespace OMA.S_mo_409036.Pf

open OMA.S_mo_409036

theorem coeff_gen {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset G),
        AddMonoidAlgebra.single (∑ x ∈ s, x) (1:ℕ) := by
  unfold generating
  simp_rw [add_comm (1 : Polynomial (AddMonoidAlgebra ℕ G))]
  rw [Finset.prod_add (fun x => Polynomial.monomial 1 (AddMonoidAlgebra.single x (1:ℕ)))
    (fun _ => (1 : Polynomial (AddMonoidAlgebra ℕ G)))]
  simp only [Finset.prod_const_one, mul_one]
  rw [Polynomial.finset_sum_coeff]
  simp only [Finset.powerset_univ]
  have h : ∀ t : Finset G, (∏ i ∈ t, (Polynomial.monomial 1) (AddMonoidAlgebra.single i (1:ℕ))).coeff k
      = if t.card = k then AddMonoidAlgebra.single (∑ x ∈ t, x) (1:ℕ) else 0 := by
    intro t
    have : (∏ i ∈ t, (Polynomial.monomial 1) (AddMonoidAlgebra.single i (1:ℕ)))
        = Polynomial.monomial t.card (AddMonoidAlgebra.single (∑ x ∈ t, x) (1:ℕ)) := by
      induction t using Finset.induction_on with
      | empty => simp; rfl
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
        simp [Polynomial.monomial_mul_monomial, AddMonoidAlgebra.single_mul_single, add_comm]
    rw [this, Polynomial.coeff_monomial]
  simp only [h]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t; simp [Finset.mem_powersetCard]

theorem part1 (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  set P := Finset.powersetCard k (Finset.univ : Finset G) with hP
  have hc : ((generating (G := G)).coeff k) ^ 3 =
      ∑ p ∈ P ×ˢ P ×ˢ P, AddMonoidAlgebra.single (total p) (1:ℕ) := by
    rw [coeff_gen, pow_three]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_product, AddMonoidAlgebra.single_mul_single, total, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    congr 1
    abel
  rw [hc, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp [hP, Finset.mem_powersetCard, and_assoc]

theorem triple_of (G : Type) [AddCommGroup G] [DecidableEq G] [Infinite G] (k : ℕ) (hk : k ≠ 0)
    (S : Finset G) (hS : S.card = k - 1) (a : G) (ha : a ∉ S) :
    ∃ p : Triples G k, p.1.1 = insert a S := by
  classical
  set σ := ∑ x ∈ S, x with hσ
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
    (S ∪ S.image (fun s => -(σ + σ + σ) - a - s))
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists] at hb
  obtain ⟨hbS, hb2⟩ := hb
  set c := -(σ + σ + σ) - a - b with hc
  have hcS : c ∉ S := by
    intro h
    exact hb2 c ⟨h, by rw [hc]; abel⟩
  refine ⟨⟨(insert a S, insert b S, insert c S), ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp only [Finset.card_insert_of_notMem ha, hS]; omega
  · simp only [Finset.card_insert_of_notMem hbS, hS]; omega
  · simp only [Finset.card_insert_of_notMem hcS, hS]; omega
  · simp only [total, Finset.sum_insert ha, Finset.sum_insert hbS, Finset.sum_insert hcS]
    rw [← hσ, hc]
    abel

theorem part2 (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  by_cases hk : k = 0
  · subst hk
    simp only [if_true]
    have : Unique (Triples G 0) :=
      { default := ⟨(∅, ∅, ∅), by simp [total]⟩
        uniq := by
          rintro ⟨⟨a, b, c⟩, ha, hb, hc, _⟩
          have h1 : a = ∅ := Finset.card_eq_zero.mp ha
          have h2 : b = ∅ := Finset.card_eq_zero.mp hb
          have h3 : c = ∅ := Finset.card_eq_zero.mp hc
          subst h1 h2 h3
          rfl }
    exact Cardinal.mk_eq_one _
  · simp only [hk, if_false]
    apply le_antisymm
    · calc Cardinal.mk (Triples G k)
          ≤ Cardinal.mk (Finset G × Finset G × Finset G) := Cardinal.mk_subtype_le _
        _ = Cardinal.mk G := by
          rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_finset_of_infinite]
          simp only [Cardinal.lift_id]
          rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
          exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)
    · obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq G (k - 1)
      choose f hf using fun g : ((↑S : Set G)ᶜ : Set G) =>
        triple_of G k hk S hS g.1 (fun h => g.2 (Finset.mem_coe.mpr h))
      have hinj : Function.Injective f := by
        intro g1 g2 h
        have e1 := hf g1
        have e2 := hf g2
        rw [h] at e1
        have : insert g1.1 S = insert g2.1 S := by rw [← e1, ← e2]
        have hg1 : g1.1 ∈ insert g2.1 S := by rw [← this]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hg1 with h1 | h1
        · exact Subtype.ext h1
        · exact absurd (Finset.mem_coe.mpr h1) g1.2
      calc Cardinal.mk G = Cardinal.mk ((↑S : Set G)ᶜ : Set G) :=
            (Cardinal.mk_compl_finset_of_infinite S).symm
        _ ≤ _ := Cardinal.mk_le_of_injective hinj

end OMA.S_mo_409036.Pf

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  refine ⟨fun G _ _ k => ?_, fun G _ _ k => ?_⟩
  · exact OMA.S_mo_409036.Pf.part1 G k
  · exact OMA.S_mo_409036.Pf.part2 G k
