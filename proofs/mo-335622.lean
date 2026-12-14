import OMAStatements.S_mo_335622
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_335622 Finset

namespace QuiverProof

private theorem bounds (d : Fin 4 → ℕ) (i : Fin 4) :
    2 * (d i : ℤ)^2 ≤ 4 * titsForm sq4Arrows sq4Rels (fun j => (d j : ℤ)) := by
  have aux (a b c e : ℤ) :
      let q := a^2 + b^2 + c^2 + e^2 - (a*b + a*c + b*e + c*e) + a*e
      2*a^2 ≤ 4*q ∧ 2*b^2 ≤ 4*q ∧ 2*c^2 ≤ 4*q ∧ 2*e^2 ≤ 4*q := by
    dsimp
    have h := sq_nonneg (2*b-a-e)
    have g := sq_nonneg (2*c-a-e)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [h, g, sq_nonneg e]
    · linarith only [g, sq_nonneg (a-e), sq_nonneg (a+e-b)]
    · linarith only [h, sq_nonneg (a-e), sq_nonneg (a+e-c)]
    · linarith only [h, g, sq_nonneg a]
  have H := aux (d 0) (d 1) (d 2) (d 3)
  norm_num [titsForm, Fin.sum_univ_succ, sq4Arrows, sq4Rels]
  dsimp at H
  fin_cases i <;> simp <;> linarith only [H]

private def potential {k : Type} [Field k] {n : ℕ}
    (p : Fin (n+1) → Fin (n+1)) (hp : ∀ i, i ≠ 0 → p i < i)
    (c : Fin (n+1) → k) (i : Fin (n+1)) : k :=
  if _h : i ≠ 0 then c i + potential p hp c (p i) else 0
termination_by i.val
decreasing_by exact hp i _h

end QuiverProof

open QuiverProof

theorem OMA.solution : type_of% @OMA.S_mo_335622.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n a r J d hd
    have H (b : Fin n → Fin n → ℕ) (i j : Fin n) :
        (restrictArrows b J i j : ℤ) * d i * d j = (b i j : ℤ) * d i * d j := by
      by_cases hi : i ∈ J
      · by_cases hj : j ∈ J
        · simp [restrictArrows, hi, hj]
        · simp [hd j hj]
      · simp [hd i hi]
    simp only [titsForm, H]
  · intro n a r i j hij ai aj aji ha ri rj rij rji hp
    let s : Finset (Fin n) := {i, j}
    let d := fun x => if x ∈ s then 1 else 0
    have P := hp d ⟨i, by simp [d, s]⟩
    have S (f : Fin n → ℤ) (hf : ∀ x, x ∉ s → f x = 0) :
        ∑ x, f x = f i + f j := by
      calc
        _ = ∑ x ∈ s, f x := (sum_subset (subset_univ s) (fun x _ hx => hf x hx)).symm
        _ = _ := by simp [s, hij]
    have B (b : Fin n → Fin n → ℕ) :
        (∑ x, ∑ y, (b x y : ℤ) * d x * d y) =
        (b i i : ℤ) + b i j + (b j i + b j j) := by
      have row (x : Fin n) := S (fun y => (b x y : ℤ) * d x * d y)
        (by intro y hy; simp [d, hy])
      rw [S _ (by intro x hx; simp [d, hx]), row, row]
      simp [d, s]
    unfold titsForm at P
    rw [B, B, S _ (by intro x hx; simp [d, hx])] at P
    simp [d, s, ai, aj, aji, ri, rj, rij, rji] at P
    omega
  · intro k _ a b c d e f h
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨-e-a, -e, -f, 0, -e-c, by ring, ?_, by ring, ?_, by ring, by ring⟩
    · linear_combination -h₁
    · linear_combination -h₂
  · intro i hi k hk j _ hjk
    by_cases h : j = 3
    · subst j
      have sink : ∀ x, Reachable ex5Arrows 3 x → x = 3 := by
        intro x hx
        induction hx with
        | refl => rfl
        | tail _ he ih =>
          rw [ih] at he
          have hn : ∀ y, ¬ HasEdge ex5Arrows 3 y := by unfold HasEdge; decide
          exact (hn _ he).elim
      rw [sink k hjk] at hk
      exact hk
    · fin_cases j <;> first | decide | contradiction
  · intro k _ h
    obtain ⟨u, v, w, t, h₁, h₂, h₃, h₄⟩ := h
    apply one_ne_zero (α := k)
    linear_combination h₁ - h₂ - h₃ + h₄
  · intro hp
    have H := hp (fun i => if i = 3 then 0 else 1) ⟨0, by decide⟩
    simp only [titsForm, Fin.sum_univ_succ] at H
    revert H
    decide
  · unfold IsTriangular
    decide
  · intro k _ a b c d h
    unfold IsSq4Deriv at h
    refine ⟨0, a, b, c+a, by ring, by ring, by ring, ?_⟩
    linear_combination -h
  · intro d hd
    obtain ⟨i, hi⟩ := hd
    have h : 0 < (d i : ℤ) := by omega
    linarith only [bounds d i, mul_pos h h]
  · intro d hd
    have H (i : Fin 4) : d i ≤ 1 := by
      have h := bounds d i
      rw [hd.2] at h
      by_contra hn
      have g : 2 ≤ (d i : ℤ) := by omega
      nlinarith
    exact ⟨H 0, H 1, H 2, H 3⟩
  · intro k _ n p hp c
    refine ⟨potential p hp c, ?_⟩
    intro i hi
    rw [potential, dif_pos hi, add_sub_cancel_right]
