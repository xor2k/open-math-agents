import OMAStatements.S_mo_140324
import Mathlib

namespace H140324

def g (n : ℕ) : ℚ := if Even n then 1 else 2

lemma quot_int (n : ℕ) : ∃ k : ℤ, (Nat.choose (2 * n) n : ℚ) / g n = k := by
  unfold g
  split_ifs with h
  · exact ⟨(Nat.choose (2 * n) n : ℤ), by simp⟩
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0
    obtain ⟨m, hm⟩ := Nat.two_dvd_centralBinom_of_one_le hn
    refine ⟨(m : ℤ), ?_⟩
    rw [← Nat.centralBinom_eq_two_mul_choose, hm]
    push_cast
    ring

end H140324

open H140324 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140324.main) := by
  intro hC
  have hrec : ∃ r : LinearRecurrence ℚ, 0 < r.order ∧ r.IsSolution g := by
    refine ⟨⟨2, ![1, 0]⟩, by norm_num, ?_⟩
    intro n
    simp only [Fin.sum_univ_two]
    simp [g, Nat.even_add]
  have hnz : ∀ n, g n ≠ 0 := by
    intro n; unfold g; split_ifs <;> norm_num
  set S := Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / g n)
  have hle : S ≤ (Int.castRingHom ℚ).range := by
    rw [Subring.closure_le]
    rintro x ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := quot_int n
    exact ⟨k, by simp [hk]⟩
  have hft : Algebra.FiniteType ℤ S := by
    apply Algebra.FiniteType.of_surjective (Algebra.ofId ℤ S)
    intro x
    obtain ⟨k, hk⟩ := hle x.2
    refine ⟨k, Subtype.ext ?_⟩
    simp
    simpa using hk
  obtain ⟨p, -, hp⟩ := hC g hrec hnz hft
  have h1 : p = Polynomial.C 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((2 * k : ℕ) : ℚ))
    · intro a b hab; simp at hab; exact hab
    · intro k
      simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
      rw [← hp]; simp [g]
  have := hp 1
  rw [h1] at this
  simp [g] at this
