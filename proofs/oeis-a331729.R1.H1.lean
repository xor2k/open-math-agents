import OMAReductions.R_oeis_a331729_R1
import Mathlib

namespace OMA.A331729

open S_oeis_a331729 R_oeis_a331729_R1

private def values : List ℕ :=
  [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38, 47, 48, 53, 57, 62, 69, 72, 77]

private def earlierTerms (k : ℕ) : List ℕ := (values.take (k + 2)).reverse

private def representations (l : List ℕ) (m : ℕ) : ℕ :=
  ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card

/-- A uniquely represented candidate is the next Ulam term if every intervening candidate fails. -/
private theorem next_of_checks (l : List ℕ) (m : ℕ)
    (hgt : l.headD 0 < m) (hcount : representations l m = 1)
    (hmin : ∀ i : Fin (m - (l.headD 0 + 1)),
      representations l (l.headD 0 + 1 + i.val) ≠ 1) : next l = m := by
  change sInf {b | l.headD 0 < b ∧ representations l b = 1} = m
  have hm : m ∈ {b | l.headD 0 < b ∧ representations l b = 1} := ⟨hgt, hcount⟩
  refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ ?_)
  rintro b ⟨hbgt, hbcount⟩
  by_contra! hlt
  have heq : l.headD 0 + 1 + (b - (l.headD 0 + 1)) = b := by omega
  exact hmin ⟨b - (l.headD 0 + 1), by omega⟩ (by simpa only [heq] using hbcount)

/-- Check the twenty steps after the initial terms 1 and 2. -/
private theorem checked_candidates : ∀ k : Fin 20,
    let l := earlierTerms k.val
    let m := values.getD (k.val + 2) 0
    l.headD 0 < m ∧ representations l m = 1 ∧
      ∀ i : Fin (m - (l.headD 0 + 1)), representations l (l.headD 0 + 1 + i.val) ≠ 1 := by
  decide

private theorem next_earlierTerms (k : ℕ) (hk : k < 20) :
    next (earlierTerms k) = values.getD (k + 2) 0 := by
  obtain ⟨hgt, hcount, hmin⟩ := checked_candidates ⟨k, hk⟩
  exact next_of_checks _ _ hgt hcount hmin

private theorem terms_eq_earlierTerms (k : ℕ) (hk : k ≤ 20) :
    terms k = earlierTerms k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next (terms k) :: terms k = earlierTerms (k + 1)
    rw [ih (by omega), next_earlierTerms k (by omega)]
    have h : k + 2 < values.length := by change k + 2 < 22; omega
    simp only [earlierTerms, show k + 1 + 2 = (k + 2) + 1 by omega,
      List.take_succ_eq_append_getElem h, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.getD_eq_getElem?_getD, getElem?_pos values (k + 2) h,
      Option.getD_some]

private theorem u_eq_values (n : ℕ) (hn : 3 ≤ n) (h22 : n ≤ 22) :
    u n = values.getD (n - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [u_succ_succ_succ, terms_eq_earlierTerms k (by omega), next_earlierTerms k (by omega),
    show k + 3 - 1 = k + 2 by omega]

private theorem checked_inequalities : ∀ n : Fin 21, 5 ≤ n.val →
    values.getD (n.val + 2 - 1) 0 < 2 * values.getD (n.val - 1) 0 := by
  decide

end OMA.A331729

theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  intro n hn h20
  rw [A331729.u_eq_values (n + 2) (by omega) (by omega),
    A331729.u_eq_values n (by omega) (by omega)]
  exact A331729.checked_inequalities ⟨n, by omega⟩ hn
