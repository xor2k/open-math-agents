import OMAStatements.S_mo_260631
import Mathlib

namespace OMA.Helper260631
open OMA.S_mo_260631

lemma tail_self (steps : ℕ → ℤ) (k : ℕ) : tailProd steps k k = 1 := by
  cases k <;> simp [tailProd]

lemma tail_succ (steps : ℕ → ℤ) (r k : ℕ) (h : r ≤ k) :
    tailProd steps r (k+1) = tailProd steps r k * steps k := by
  simp [tailProd, h]

lemma sum_scale (steps e : ℕ → ℤ) (k : ℕ) : ∀ j, j ≤ k →
    sumProd (fun r => tailProd steps (r+1) (k+1)) e j
      = steps k * sumProd (fun r => tailProd steps (r+1) k) e j := by
  intro j
  induction j with
  | zero => intro _; simp [sumProd]
  | succ j ih =>
    intro hj
    simp only [sumProd]
    rw [ih (by omega), tail_succ steps (j+1) k (by omega)]
    ring

lemma towerH_closed (steps e : ℕ → ℤ) (h : ℤ) : ∀ k, towerH steps e h k =
    tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r+1) k) e k := by
  intro k
  induction k with
  | zero => simp [towerH, tailProd, sumProd]
  | succ k ih =>
    show steps k * towerH steps e h k - e k = _
    rw [ih]
    simp only [sumProd]
    rw [sum_scale steps e k k le_rfl, tail_succ steps 0 k (Nat.zero_le _), tail_self]
    ring

lemma basis_closed (steps a e : ℕ → ℤ) (h : ℤ) : ∀ k,
    towerBasisSum steps a e h (k+1) = steps 0 * a 0 * h - sumProd a e (k+1) := by
  intro k
  induction k with
  | zero => simp only [towerBasisSum, towerH, sumProd]; ring
  | succ k ih =>
    rw [towerBasisSum, ih]
    simp only [towerH, sumProd]
    ring

lemma basis_pos (steps a e : ℕ → ℤ) (h : ℤ) : ∀ k,
    (∀ r, r < k + 1 → 0 ≤ towerH steps e h r) →
    (∀ r, r + 1 < k + 1 → steps (r+1) * a (r+1) ≤ a r) →
    0 ≤ towerBasisSum steps a e h (k+1) - a k * towerH steps e h (k+1) := by
  intro k
  induction k with
  | zero => intro _ _; simp [towerBasisSum]
  | succ k ih =>
    intro hH hs
    have e2 : k + 1 + 1 = k + 2 := rfl
    rw [e2, towerBasisSum]
    have i1 := ih (fun r hr => hH r (by omega)) (fun r hr => hs r (by omega))
    have h1 := hH (k+1) (by omega)
    have h2 := hs k (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h1]

end OMA.Helper260631

open OMA.S_mo_260631 OMA.Helper260631 in
theorem OMA.solution : type_of% @OMA.S_mo_260631.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a b m
    simp only [pair3, curveF1, curveF2, curveLPrime]
    refine ⟨by ring, by ring, by ring, ?_, ?_, ?_⟩
    · intro hm
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by nlinarith, by linarith, by linarith⟩
    · intro hm; linarith
    · intro h; linarith
  · intro n a b n1 n2 m h e1 e2
    simp only [pair3, curveLPrime]
    refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
    intro hX hY hh hb hab hna
    nlinarith [mul_pos hb hX, mul_nonneg (sub_nonneg.2 hab) hY, mul_nonneg (sub_nonneg.2 hna) hh]
  · intro k hk steps a e n h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have hid : towerPair n a e h (j+1) = (n - steps 0 * a 0) * h + towerBasisSum steps a e h (j+1) := by
      rw [towerPair, basis_closed]; ring
    refine ⟨towerH_closed steps e h (j+1), hid, ?_⟩
    intro hHk hH ha hs hn
    have ha' : 0 < a j := by simpa using ha
    have hp := basis_pos steps a e h j hH hs
    have h0 : 0 ≤ h := hH 0 (by omega)
    rw [hid]
    nlinarith [mul_pos ha' hHk, mul_nonneg (sub_nonneg.2 hn) h0]
