import OMAStatements.S_mo_140650
import Mathlib

namespace OMA_Helpers

theorem period {M : Type} [AddCommGroup M] [Finite M] (s : M ≃+ M) :
    ∃ k : ℕ, 0 < k ∧ (⇑s)^[k] = id := by
  haveI : Finite (Equiv.Perm M) := inferInstance
  refine ⟨orderOf (s.toEquiv : Equiv.Perm M), orderOf_pos _, ?_⟩
  have h := Equiv.Perm.iterate_eq_pow (s.toEquiv : Equiv.Perm M)
    (orderOf (s.toEquiv : Equiv.Perm M))
  rw [pow_orderOf_eq_one] at h
  exact h

theorem sum_block {M : Type} [AddCommGroup M] (g : ℕ → M) (a : ℕ)
    (h : ∀ n i, g (a * n + i) = g i) (n : ℕ) :
    ∑ i ∈ Finset.range (a * n), g i = n • ∑ i ∈ Finset.range a, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    simp only [h]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_140650.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ s
    obtain ⟨k, hk, h⟩ := OMA_Helpers.period s
    exact ⟨k, hk, fun x => by rw [h]; rfl⟩
  · intro M N _ _ _ _ s t
    obtain ⟨a, ha, hs⟩ := OMA_Helpers.period s
    obtain ⟨b, hb, ht⟩ := OMA_Helpers.period t
    refine ⟨a * b, Nat.mul_pos ha hb, fun f j x => ?_⟩
    have h1 : (⇑s)^[a * b * j] = id := by
      rw [mul_assoc, Function.iterate_mul, hs, Function.iterate_id]
    have h2 : (⇑t)^[a * b * j] = id := by
      rw [mul_comm a b, mul_assoc, Function.iterate_mul, ht, Function.iterate_id]
    rw [h1, h2]; rfl
  · intro M _ _ s m _
    obtain ⟨a, ha, hs⟩ := OMA_Helpers.period s
    refine ⟨a * Nat.card M, Nat.mul_pos ha Nat.card_pos, fun c => ?_⟩
    rw [OMA_Helpers.sum_block (fun i => (⇑s)^[m * i] c) a]
    · exact card_nsmul_eq_zero'
    · intro n i
      have h1 : m * (a * n + i) = a * (m * n) + m * i := by ring
      have h2 : (⇑s)^[a * (m * n)] = id := by
        rw [Function.iterate_mul, hs, Function.iterate_id]
      simp only [h1, Function.iterate_add, h2, Function.id_comp]
  · intro m k hk c hc
    have h : ∀ n : ℕ, (⇑(AddEquiv.refl ℚ))^[n] c = c := fun n => by
      have : (⇑(AddEquiv.refl ℚ)) = id := rfl
      rw [this, Function.iterate_id]; rfl
    simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hk.ne') hc
