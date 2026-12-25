import OMAStatements.S_mo_491702
import Mathlib

namespace OMA_Helpers

lemma sum_mod (m s : ℕ) (f : Fin s → ℕ) (h : ∀ i, f i ≡ 1 [MOD m]) :
    (∑ i : Fin s, f i) % m = s % m := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.add_comm]
    exact Nat.ModEq.add (ih (fun i => f i.succ) (fun i => h i.succ)) (h 0)

lemma not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q < p) : p % q ≠ 0 := by
  intro h0
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (Nat.dvd_of_mod_eq_zero h0)
  omega

lemma sq24 (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 := not_dvd hp Nat.prime_two (by omega)
  have h3 := not_dvd hp Nat.prime_three (by omega)
  have key : ∀ r < 24, r % 2 ≠ 0 → r % 3 ≠ 0 → r ^ 2 % 24 = 1 := by decide
  rw [Nat.pow_mod]
  exact key (p % 24) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_491702.main := by
  refine ⟨OMA_Helpers.sq24, ?_, ?_, ?_⟩
  · intro s p hp
    exact OMA_Helpers.sum_mod 24 s _ (fun i => OMA_Helpers.sq24 _ (hp i).1 (hp i).2)
  · intro s k p hp
    refine OMA_Helpers.sum_mod 2 s _ (fun i => ?_)
    have h2 := OMA_Helpers.not_dvd (hp i).1 Nat.prime_two (by have := (hp i).2; omega)
    have h1 : p i ≡ 1 [MOD 2] := by unfold Nat.ModEq; omega
    simpa using h1.pow k
  · rintro s k ⟨m, rfl⟩ p hp
    refine OMA_Helpers.sum_mod 3 s _ (fun i => ?_)
    have h24 := OMA_Helpers.sq24 _ (hp i).1 (hp i).2
    have h1 : p i ^ 2 ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    rw [pow_mul]
    simpa using h1.pow m
