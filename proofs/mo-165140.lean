import OMAStatements.S_mo_165140
import Mathlib

open OMA.S_mo_165140

namespace OMA_Helpers

lemma sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

lemma local_eq {V : Type} (D : Data V) (c : Loop V) :
    localProduct D c = -sign (q D c) := by
  unfold q
  simp only [sign_xor, show sign true = -1 by rfl, neg_one_mul, neg_neg]
  induction c with
  | nil => rfl
  | cons a t ih =>
    rw [localProduct, ih, parity, parity, sign_xor, sign_xor]
    ring

lemma pair_eq (a b : Bool) :
    1 - -sign a - -sign b - (-sign a) * (-sign b) = sign (a && b) * 2 := by
  cases a <;> cases b <;> decide

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  induction cycles with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rw [stateSum, local_eq, local_eq, pair_eq, ih, arf, sign_xor, List.length_cons, pow_succ]
    ring
