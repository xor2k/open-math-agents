import OMAReductions.R_oeis_a195378_R1
import Mathlib

/-! `F(n)` is pandigital for `285 < n ≤ 5000`, by a verified finite computation.

`go k m ds` scans at most `k` low decimal digits of `m`, deleting each digit seen from the list
`ds` of digits still missing, and succeeds once `ds` is empty; success implies every element of
`ds` is a decimal digit of `m`. `chk a b k` runs this test along `k` consecutive Fibonacci
numbers starting from the pair `(a, b) = (F(n), F(n+1))`. -/

namespace A195378

open OMA.S_oeis_a195378

def go : ℕ → ℕ → List ℕ → Bool
  | 0, _, ds => ds.isEmpty
  | k + 1, m, ds => ds.isEmpty || (m != 0 && go k (m / 10) (ds.erase (m % 10)))

theorem go_spec : ∀ (k m : ℕ) (ds : List ℕ), go k m ds = true → ∀ d ∈ ds, d ∈ Nat.digits 10 m
  | 0, m, ds, h, d, hd => by
    simp [go] at h
    simp [h] at hd
  | k + 1, m, ds, h, d, hd => by
    simp only [go, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨hm, h⟩
    · simp [List.isEmpty_iff] at h
      simp [h] at hd
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
      by_cases hdm : d = m % 10
      · simp [hdm]
      · exact List.mem_cons_of_mem _ (go_spec k (m / 10) _ h d ((List.mem_erase_of_ne hdm).2 hd))

def chk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | a, b, k + 1 => go 2000 a (List.range 10) && chk b (a + b) k

theorem chk_spec : ∀ (k n : ℕ), chk (Nat.fib n) (Nat.fib (n + 1)) k = true →
    ∀ i < k, IsPandigital (Nat.fib (n + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, n, h, i, hi => by
    simp only [chk, Bool.and_eq_true] at h
    rw [← Nat.fib_add_two] at h
    rcases i with _ | i
    · intro d hd
      exact go_spec _ _ _ h.1 d (List.mem_range.2 hd)
    · have := chk_spec k (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem c0 : chk (Nat.fib 286) (Nat.fib 287) 4715 = true := by decide +kernel

end A195378

theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n h1 h2
  have := A195378.chk_spec 4715 286 A195378.c0 (n - 286) (by omega)
  rwa [show 286 + (n - 286) = n by omega] at this
