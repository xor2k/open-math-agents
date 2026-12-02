import OMAStatements.S_oeis_a141387
import Mathlib

namespace OMA.S_oeis_a141387

lemma raising_sq (n : ℕ) (r c : Fin (n+1)) :
    raising n r c * raising n r c = if r.val = c.val + 1 then (((n - c.val) * (c.val + 1) : ℕ) : ℂ) else 0 := by
  unfold raising
  split_ifs
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  · simp

lemma raising_cross (n : ℕ) (r c : Fin (n+1)) :
    raising n r c * raising n c r = 0 := by
  unfold raising
  split_ifs with h1 h2 <;> first | omega | simp

lemma sum_sq (n : ℕ) (k : Fin (n+1)) :
    ∑ j : Fin (n+1), (raising n k j * raising n k j + raising n j k * raising n j k)
      = (triangle n k.val : ℂ) := by
  simp only [raising_sq, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => if k.val = j + 1 then (((n - j) * (j + 1) : ℕ) : ℂ) else 0) (n+1)]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = k.val + 1 then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0) (n+1)]
  obtain ⟨k, hk⟩ := k
  simp only [triangle]
  rw [Finset.sum_ite_eq' (Finset.range (n+1))]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp
    intro h; subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : ∀ j ∈ Finset.range (n+1), (if m + 1 = j + 1 then (((n - j) * (j + 1) : ℕ) : ℂ) else 0)
        = if m = j then (((n - m) * (m + 1) : ℕ) : ℂ) else 0 := by
      intro j _
      simp only [Nat.add_right_cancel_iff]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq (Finset.range (n+1))]
    rw [if_pos (by simp; omega)]
    obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m+1), by omega⟩
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp
    · rw [if_pos (by simp; omega)]
      norm_cast
      have e1 : m + 1 + d - m = d + 1 := by omega
      have e2 : m + 1 + d - (m + 1) = d := by omega
      rw [e1, e2]
      ring

theorem sol : ∀ (n : ℕ) (k : Fin (n + 1)),
    (J₁ n * J₁ n) k k = (triangle n k.val : ℂ) / 4 ∧
    (J₂ n * J₂ n) k k = (triangle n k.val : ℂ) / 4 := by
  intro n k
  have h := sum_sq n k
  have hc := fun j => raising_cross n k j
  have key : ∀ c : ℂ, (∀ j, ((c * (raising n k j + raising n j k)) * (c * (raising n j k + raising n k j)))
        = c ^ 2 * (raising n k j * raising n k j + raising n j k * raising n j k) + 2 * c ^ 2 * (raising n k j * raising n j k)) := by
    intro c j; ring
  constructor
  · simp only [J₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    simp only [key, hc, mul_zero, add_zero, ← Finset.mul_sum, h]
    ring
  · simp only [J₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    have key2 : ∀ j, (((-Complex.I / 2) * (raising n k j - raising n j k)) * ((-Complex.I / 2) * (raising n j k - raising n k j)))
        = (1/4 : ℂ) * (raising n k j * raising n k j + raising n j k * raising n j k) := by
      intro j
      have := hc j
      linear_combination (-(1/4 : ℂ) * (raising n k j * raising n k j + raising n j k * raising n j k)) * Complex.I_sq + (Complex.I ^ 2 / 2) * this
    simp only [key2, ← Finset.mul_sum, h]
    ring

end OMA.S_oeis_a141387

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := OMA.S_oeis_a141387.sol
