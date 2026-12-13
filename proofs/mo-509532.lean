import OMAStatements.S_mo_509532
import Mathlib.Order.Interval.Finset.Nat

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W hW
  choose pick hpick hgt using fun n => (hW n).exists_gt
  let f : ℕ → ℕ := Nat.rec 0 (fun n x => pick n x + 1)
  have step (n : ℕ) : f (n + 1) = pick n (f n) + 1 := rfl
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [step]
    exact Nat.lt_succ_of_lt (hgt n (f n))
  refine ⟨Set.range f, Set.infinite_range_of_injective hf.injective, ?_⟩
  intro n hsub
  obtain ⟨m, hm⟩ := hsub (hpick n (f n))
  rcases le_or_gt m n with h | h
  · exact (hf.monotone h).not_gt (hm.symm ▸ hgt n (f n) : f n < f m)
  · have hle := hf.monotone (Nat.succ_le_of_lt h)
    rw [step, hm] at hle
    exact Nat.not_succ_le_self _ hle
