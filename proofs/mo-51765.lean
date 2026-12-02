import OMAStatements.S_mo_51765
import Mathlib

namespace OMA.P51765
universe u v

theorem iter_small {σ : Type v} [Fintype σ] (f : σ → σ) (s : σ) :
    ∀ k : ℕ, 0 < k → ∃ k' : ℕ, k' < Fintype.card σ ∧ f^[k] s = f^[k' + 1] s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hle : k ≤ Fintype.card σ
    · exact ⟨k - 1, by omega, by congr 1; omega⟩
    · push Not at hle
      obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Fintype.card σ + 1) => f^[i.val] (f s)) (by simp)
      have key : ∀ i j : ℕ, i < j → j ≤ Fintype.card σ → f^[i] (f s) = f^[j] (f s) →
          ∃ k' : ℕ, k' < Fintype.card σ ∧ f^[k] s = f^[k' + 1] s := by
        intro i j hij hj hfe
        have h1 : f^[k] s = f^[k - 1 - j] (f^[j] (f s)) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply]
          congr 1; omega
        have h2 : f^[k - (j - i)] s = f^[k - 1 - j] (f^[i] (f s)) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply]
          congr 1; omega
        obtain ⟨k', hk', hk'e⟩ := ih (k - (j - i)) (by omega) (by omega)
        refine ⟨k', hk', ?_⟩
        rw [h1, ← hfe, ← h2, hk'e]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact key a b h (by omega) he
      · exact key b a h (by omega) he.symm

def T {α : Type u} {σ : Type v} (M : DFA α σ) (w : List α) : σ → σ := fun s => M.evalFrom s w

theorem T_append {α : Type u} {σ : Type v} (M : DFA α σ) (a b : List α) :
    T M (a ++ b) = T M b ∘ T M a := by
  funext s; simp [T, DFA.evalFrom_of_append]

theorem short_word {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (M : DFA α σ) :
    ∀ n : ℕ, ∀ w : List α, w.length = n → ∃ w' : List α,
      w'.length < Fintype.card (σ → σ) ∧ T M w' = T M w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hlt : n < Fintype.card (σ → σ)
    · exact ⟨w, by omega, rfl⟩
    · push Not at hlt
      obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (n + 1) => T M (w.take i.val)) (by rw [Fintype.card_fin]; omega)
      have key : ∀ i j : ℕ, i < j → j ≤ n → T M (w.take i) = T M (w.take j) →
          ∃ w' : List α, w'.length < Fintype.card (σ → σ) ∧ T M w' = T M w := by
        intro i j hij hj hfe
        obtain ⟨w', h1, h2⟩ := ih (w.take i ++ w.drop j).length
          (by simp [List.length_take, List.length_drop]; omega) _ rfl
        refine ⟨w', h1, ?_⟩
        rw [h2, T_append, hfe, ← T_append, List.take_append_drop]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact key a b h (by omega) he
      · exact key b a h (by omega) he.symm

theorem eval_repeat {α : Type u} {σ : Type v} (M : DFA α σ) (w : List α) :
    ∀ k : ℕ, ∀ s, M.evalFrom s (OMA.S_mo_51765.repeatWord w k) = (T M w)^[k] s := by
  intro k
  induction k with
  | zero => intro s; simp [OMA.S_mo_51765.repeatWord]
  | succ k ih =>
    intro s
    have : OMA.S_mo_51765.repeatWord w (k + 1) = w ++ OMA.S_mo_51765.repeatWord w k := by
      simp [OMA.S_mo_51765.repeatWord, List.replicate_succ]
    rw [this, DFA.evalFrom_of_append, ih, Function.iterate_succ_apply]
    rfl

theorem sol :
    ∀ {α : Type u} {σ : Type v}
      [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
      (M : DFA α σ) [DecidablePred M.accept],
      OMA.S_mo_51765.circularDecision M = true ↔ OMA.S_mo_51765.Circular M := by
  intro α σ _ _ _ _ M _
  unfold OMA.S_mo_51765.circularDecision
  rw [@decide_eq_true_iff _ (OMA.S_mo_51765.smallCheckDecidable M)]
  constructor
  · intro hS w hw k hk
    obtain ⟨w', hlen, hT⟩ := short_word M _ w rfl
    have hw' : M.eval w' ∈ M.accept := by
      have : M.eval w' = M.eval w := congrFun hT M.start
      rw [this]; exact hw
    obtain ⟨k', hk', hke⟩ := iter_small (T M w') M.start k hk
    have := hS ⟨w'.length, hlen⟩ ⟨w', rfl⟩ hw' ⟨k', hk'⟩
    simp only at this
    unfold DFA.eval at this ⊢
    rw [eval_repeat] at this ⊢
    rw [← hT, hke]; exact this
  · intro hC n w hw k
    exact hC w.1 hw (k.val + 1) (by omega)

end OMA.P51765

theorem OMA.solution : type_of% @OMA.S_mo_51765.main := OMA.P51765.sol
