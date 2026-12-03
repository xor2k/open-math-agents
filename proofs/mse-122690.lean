import OMAStatements.S_mse_122690
import Mathlib

open OMA.S_mse_122690

lemma and3_eq_true (p q r : Bool) (h : (p && q && r) = true) :
    p = true ∧ q = true ∧ r = true := by
  cases p <;> cases q <;> cases r
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl, rfl⟩

lemma combine_eq_true (A B : Bool → Bits → Bits → Bool) (answer : Bool) (x u v : Bits) (a b : Bool)
    (h : combine A B answer x u v a b = true) :
    ((a != b) == answer) = true ∧ A a x u = true ∧ B b x v = true :=
  and3_eq_true ((a != b) == answer) (A a x u) (B b x v) h

lemma poly_bound (P Q : Polynomial ℕ) (n ulen vlen : ℕ)
    (hu : ulen ≤ P.eval n) (hv : vlen ≤ Q.eval n) :
    ulen + vlen + 2 ≤ (P + Q + Polynomial.C 2).eval n := by
  have hpoly : (P + Q + Polynomial.C 2).eval n = P.eval n + Q.eval n + 2 := by
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C]
  rw [hpoly]
  exact Nat.add_le_add (Nat.add_le_add hu hv) (Nat.le_refl 2)

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  cases answer
  · change ¬ ((L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x)) ↔ _
    constructor
    · intro h
      rcases Classical.em (L x) with hL | hnL
      · rcases Classical.em (M x) with hM | hnM
        · rcases (a₁ x).mp hL with ⟨u, hu, hA⟩
          rcases (b₁ x).mp hM with ⟨v, hv, hB⟩
          refine ⟨u, v, true, true, hu, hv, poly_bound P Q x.length u.length v.length hu hv, ?_⟩
          unfold combine
          rw [hA, hB]
          rfl
        · exact False.elim (h (Or.inl ⟨hL, hnM⟩))
      · rcases Classical.em (M x) with hM | hnM
        · exact False.elim (h (Or.inr ⟨hM, hnL⟩))
        · rcases (a₀ x).mp hnL with ⟨u, hu, hA⟩
          rcases (b₀ x).mp hnM with ⟨v, hv, hB⟩
          refine ⟨u, v, false, false, hu, hv, poly_bound P Q x.length u.length v.length hu hv, ?_⟩
          unfold combine
          rw [hA, hB]
          rfl
    · rintro ⟨u, v, a, b, hu, hv, _, hcomb⟩
      rcases combine_eq_true A B false x u v a b hcomb with ⟨hab, hA, hB⟩
      cases a <;> cases b
      · have hnL : ¬ L x := (a₀ x).mpr ⟨u, hu, hA⟩
        have hnM : ¬ M x := (b₀ x).mpr ⟨v, hv, hB⟩
        rintro (⟨hL, _⟩ | ⟨hM, _⟩)
        · exact hnL hL
        · exact hnM hM
      · exact Bool.noConfusion hab
      · exact Bool.noConfusion hab
      · have hL : L x := (a₁ x).mpr ⟨u, hu, hA⟩
        have hM : M x := (b₁ x).mpr ⟨v, hv, hB⟩
        rintro (⟨_, hnM⟩ | ⟨_, hnL⟩)
        · exact hnM hM
        · exact hnL hL
  · change ((L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x)) ↔ _
    constructor
    · rintro (⟨hL, hnM⟩ | ⟨hM, hnL⟩)
      · rcases (a₁ x).mp hL with ⟨u, hu, hA⟩
        rcases (b₀ x).mp hnM with ⟨v, hv, hB⟩
        refine ⟨u, v, true, false, hu, hv, poly_bound P Q x.length u.length v.length hu hv, ?_⟩
        unfold combine
        rw [hA, hB]
        rfl
      · rcases (a₀ x).mp hnL with ⟨u, hu, hA⟩
        rcases (b₁ x).mp hM with ⟨v, hv, hB⟩
        refine ⟨u, v, false, true, hu, hv, poly_bound P Q x.length u.length v.length hu hv, ?_⟩
        unfold combine
        rw [hA, hB]
        rfl
    · rintro ⟨u, v, a, b, hu, hv, _, hcomb⟩
      rcases combine_eq_true A B true x u v a b hcomb with ⟨hab, hA, hB⟩
      cases a <;> cases b
      · exact Bool.noConfusion hab
      · have hnL : ¬ L x := (a₀ x).mpr ⟨u, hu, hA⟩
        have hM : M x := (b₁ x).mpr ⟨v, hv, hB⟩
        exact Or.inr ⟨hM, hnL⟩
      · have hL : L x := (a₁ x).mpr ⟨u, hu, hA⟩
        have hnM : ¬ M x := (b₀ x).mpr ⟨v, hv, hB⟩
        exact Or.inl ⟨hL, hnM⟩
      · exact Bool.noConfusion hab
