import OMAReductions.R_oeis_a285796_R1
import Mathlib
namespace A285796H1

def C : List ℕ := [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57]

def good (n : ℕ) : Bool :=
  C.any fun a => decide (0 < a ∧ a < n ∧ ArithmeticFunction.moebius a = 1 ∧
    ArithmeticFunction.moebius (n - a) = 1)

theorem good_spec (n : ℕ) (h : good n = true) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
    ArithmeticFunction.moebius a = 1 ∧ ArithmeticFunction.moebius b = 1 := by
  unfold good at h
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp h
  have ha := of_decide_eq_true ha
  exact ⟨a, n - a, ha.1, by omega, by omega, ha.2.2.1, ha.2.2.2⟩

theorem range_all (lo k : ℕ) (h : (List.range' lo k).all good = true) (n : ℕ)
    (h1 : lo ≤ n) (h2 : n < lo + k) : good n = true :=
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c1 : (List.range' 83 150).all good = true := by decide +kernel
theorem c2 : (List.range' 233 150).all good = true := by decide +kernel
theorem c3 : (List.range' 383 150).all good = true := by decide +kernel
theorem c4 : (List.range' 533 150).all good = true := by decide +kernel
theorem c5 : (List.range' 683 150).all good = true := by decide +kernel
theorem c6 : (List.range' 833 168).all good = true := by decide +kernel

end A285796H1

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n h1 h2
  apply A285796H1.good_spec
  by_cases a : n < 233
  · exact A285796H1.range_all 83 150 A285796H1.c1 n (by omega) (by omega)
  by_cases b : n < 383
  · exact A285796H1.range_all 233 150 A285796H1.c2 n (by omega) (by omega)
  by_cases c : n < 533
  · exact A285796H1.range_all 383 150 A285796H1.c3 n (by omega) (by omega)
  by_cases d : n < 683
  · exact A285796H1.range_all 533 150 A285796H1.c4 n (by omega) (by omega)
  by_cases e : n < 833
  · exact A285796H1.range_all 683 150 A285796H1.c5 n (by omega) (by omega)
  · exact A285796H1.range_all 833 168 A285796H1.c6 n (by omega) (by omega)
