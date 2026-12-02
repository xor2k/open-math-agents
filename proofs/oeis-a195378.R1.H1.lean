import OMAReductions.R_oeis_a195378_R1
import Mathlib

namespace A195378
open OMA.S_oeis_a195378

/-- Boolean pandigitality test. -/
def pb (m : ℕ) : Bool := (List.range 10).all (fun d => decide (d ∈ Nat.digits 10 m))

lemma pb_iff (m : ℕ) : pb m = true ↔ IsPandigital m := by
  unfold pb IsPandigital
  simp [List.all_eq_true, List.mem_range]

/-- number of terms among indices `a, …, a+len-1` -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cnt a len + if pb (Nat.fib (a + len)) then 1 else 0

open Classical in
lemma count_eq (a len : ℕ) : Nat.count IsTerm (a + len) = Nat.count IsTerm a + cnt a len := by
  induction len with
  | zero => simp [cnt]
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih, cnt]
    have : IsTerm (a + len) ↔ pb (Nat.fib (a + len)) = true := (pb_iff _).symm
    by_cases h : IsTerm (a + len)
    · simp [h, this.mp h]; omega
    · have h2 : ¬ pb (Nat.fib (a + len)) = true := fun x => h (this.mpr x)
      simp [h, h2]

lemma add_cnt (a l1 l2 : ℕ) : cnt a (l1 + l2) = cnt a l1 + cnt (a + l1) l2 := by
  induction l2 with
  | zero => simp [cnt]
  | succ l2 ih =>
    rw [← Nat.add_assoc, cnt, ih, cnt, Nat.add_assoc a l1 l2]
    omega

lemma c1 : cnt 0 100 = 5 := by decide +kernel
lemma c2 : cnt 100 100 = 68 := by decide +kernel
lemma c3 : cnt 200 86 = 81 := by decide +kernel
end A195378

open OMA.S_oeis_a195378 in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  classical
  unfold OMA.R_oeis_a195378_R1.H1
  have h := A195378.count_eq 0 286
  have : A195378.cnt 0 286 = 154 := by
    have := A195378.add_cnt 0 100 186
    have h2 := A195378.add_cnt 100 100 86
    simp only [Nat.zero_add] at this h2
    rw [show (286:ℕ) = 100 + 186 from rfl, this, show (186:ℕ) = 100 + 86 from rfl, h2,
      A195378.c1, A195378.c2, A195378.c3]
  simp [this] at h
  simpa using h
