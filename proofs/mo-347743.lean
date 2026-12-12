import OMAStatements.S_mo_347743
import Mathlib.Data.Sum.Order
import Mathlib.Tactic

namespace OMA.Mo347743

open OMA.S_mo_347743

private theorem equivalence (M : DiscreteOrder)
    (C : Set (M.carrier → M.carrier → Prop)) (closed : IsDelta0Closed M C) :
    (∀ R ∈ C, TI_omega2 M R) ↔
      (∀ R ∈ C, ∀ a, StrongInd M (fun b => R a b)) ∧
      (∀ R ∈ C, OrdInd M (fun a => ∀ b, R a b)) := by
  let inst : LinearOrder M.carrier := M.instLinearOrder
  constructor
  · intro ti
    constructor
    · intro R hR a step
      apply ti (fun _ b => R a b) (closed.2 R hR a) _ M.zero
      intro c b ih
      apply step b
      intro d hd
      exact ih c d (Or.inr ⟨rfl, hd⟩)
    · intro R hR base step
      let S : M.carrier → M.carrier → Prop :=
        fun a b => ∀ c, c ≤ a → R c b
      have hS : S ∈ C := closed.1 R hR
      have all : ∀ a b, S a b := ti S hS (by
        intro a b ih
        have earlier : ∀ d, d < a → ∀ e, R d e := by
          intro d hd e
          exact ih d e (Or.inl hd) d le_rfl
        have current : R a b := by
          rcases M.zero_or_succ a with ha | ⟨d, ha⟩
          · rw [ha]
            exact base b
          · rw [ha]
            apply step d
            exact earlier d (ha ▸ M.lt_succ d)
        intro c hc
        rcases lt_or_eq_of_le hc with h | rfl
        · exact earlier c h b
        · exact current)
      exact fun a b => all a b a le_rfl
  · rintro ⟨strong, ordinary⟩ R hR progress
    let S : M.carrier → M.carrier → Prop :=
      fun a b => ∀ c, c ≤ a → R c b
    have hS : S ∈ C := closed.1 R hR
    have row : ∀ a : M.carrier, (∀ c, c < a → ∀ b, R c b) → ∀ b, R a b := by
      intro a prev
      apply strong R hR a
      intro b ih
      apply progress a b
      intro c d h
      rcases h with h | ⟨h, hd⟩
      · exact prev c h d
      · change c = a at h
        subst c
        exact ih d hd
    have all : ∀ a b, S a b := ordinary S hS (by
      intro b c hc
      have hc' : c = M.zero := le_antisymm hc (M.zero_le c)
      subst c
      exact row M.zero (fun d hd => (not_lt_of_ge (M.zero_le d) hd).elim) b) (by
      intro a ih b c hc
      rcases lt_or_eq_of_le hc with h | rfl
      · exact ih b c ((M.lt_succ_iff c a).1 h)
      · exact row (M.succ a) (fun d hd e => ih e d ((M.lt_succ_iff d a).1 hd)) b)
    exact fun a b => all a b a le_rfl

private def sumSucc : ℕ ⊕ₗ ℤ → ℕ ⊕ₗ ℤ
  | Sum.inl n => Sum.inlₗ (n + 1)
  | Sum.inr z => Sum.inrₗ (z + 1)

private def model : DiscreteOrder where
  carrier := ℕ ⊕ₗ ℤ
  instLinearOrder := inferInstance
  zero := Sum.inlₗ 0
  succ := sumSucc
  zero_le := by
    rintro (n | z)
    · exact Sum.Lex.inl (Nat.zero_le n)
    · exact Sum.Lex.sep _ _
  lt_succ := by
    rintro (n | z)
    · exact Sum.Lex.inl (by omega)
    · exact Sum.Lex.inr (by omega)
  lt_succ_iff := by
    rintro (n | z) (m | w)
    · constructor
      · intro h
        cases h with
        | inl h => exact Sum.Lex.inl (by omega)
      · intro h
        cases h with
        | inl h => exact Sum.Lex.inl (by omega)
    · exact ⟨fun _ => Sum.Lex.sep _ _, fun _ => Sum.Lex.sep _ _⟩
    · constructor <;> intro h <;> exact nomatch h
    · constructor
      · intro h
        cases h with
        | inr h => exact Sum.Lex.inr (by omega)
      · intro h
        cases h with
        | inr h => exact Sum.Lex.inr (by omega)
  zero_or_succ := by
    rintro (n | z)
    · cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨Sum.inlₗ n, rfl⟩
    · right
      refine ⟨Sum.inrₗ (z - 1), ?_⟩
      change Sum.inr z = Sum.inr (z - 1 + 1)
      congr 1
      omega

private def isNat : model.carrier → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

private theorem failure :
    ∃ (M : DiscreteOrder) (R : M.carrier → M.carrier → Prop),
      ¬ TI_omega2 M R ∧ ¬ OrdInd M (fun a => ∀ b, R a b) := by
  refine ⟨model, fun a _ => isNat a, ?_, ?_⟩
  · intro ti
    have progress : ∀ a b : model.carrier,
        (∀ c d, LexLT model (c, d) (a, b) → isNat c) → isNat a := by
      rintro (n | z) b ih
      · trivial
      · exact ih (Sum.inrₗ (z - 1)) b
          (Or.inl (Sum.Lex.inr (by omega)))
    exact ti progress (Sum.inrₗ 0) model.zero
  · intro ordinary
    exact ordinary (fun _ => True.intro) (by
      rintro (n | z) ih b
      · trivial
      · exact ih b) (Sum.inrₗ 0) model.zero

end OMA.Mo347743

theorem OMA.solution : type_of% @OMA.S_mo_347743.main :=
  ⟨OMA.Mo347743.equivalence, OMA.Mo347743.failure⟩
