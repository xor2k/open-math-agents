import OMAStatements.S_mo_486151
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_486151.Proof

private theorem genus_le_section (gH g k R : Nat) (hk : 1 ≤ k)
    (hrh : 2 * gH + 2 * k = 2 * k * g + R + 2) : g ≤ gH := by
  by_cases h : g ≤ gH
  · exact h
  · have hstep : gH + 1 ≤ g := by omega
    have hbase : gH ≤ k * gH := by
      simpa using Nat.mul_le_mul_right gH hk
    have hmul := Nat.mul_le_mul_left k hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.mul_assoc] at hrh
    omega

private theorem rigidity (d gH g k R : Nat) (hd : 4 ≤ d) (hk : 1 ≤ k)
    (hgH : gH ≤ planeGenus d)
    (hrh : 2 * gH + 2 * k = 2 * k * g + R + 2)
    (hgeq : g = planeGenus d) : k = 1 ∧ R = 0 ∧ gH = planeGenus d := by
  have hg : 3 ≤ g := by
    rw [hgeq, planeGenus, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hk1 : k = 1 := by
    by_cases h : k = 1
    · exact h
    · have hk2 : 2 ≤ k := by omega
      have hmul := Nat.mul_le_mul_right (g - 1) hk2
      have hkg : k * g = k * (g - 1) + k := calc
        k * g = k * ((g - 1) + 1) := congrArg (fun n => k * n) (by omega)
        _ = k * (g - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_assoc, hkg] at hrh
      omega
  simp [hk1] at hrh
  exact ⟨hk1, by omega, by omega⟩

private theorem intPow_one (n : Nat) : intPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intPow, ih]

private theorem intPow_zero {n : Nat} (hn : 1 ≤ n) : intPow 0 n = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [intPow]

private theorem gradient (m : Nat) (hm : 2 ≤ m) (a b c e : Int)
    (h : ∀ x y z w : Int,
      a * dFx m x y + b * dFy m x y + c * dFz m z + e * dFw m w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have hzero : intPow 0 (2 * m - 1) = 0 := intPow_zero (by omega)
  have hm_ne : (2 * (m : Int)) ≠ 0 := by omega
  have vanish (v : Int) (hv : v * (2 * (m : Int)) = 0) : v = 0 :=
    (Int.mul_eq_zero.mp hv).resolve_right hm_ne
  refine ⟨vanish a ?_, vanish b ?_, vanish c ?_, vanish e ?_⟩
  · simpa [dFx, dFy, dFz, dFw, intPow_one, hzero] using h 1 0 0 0
  · simpa [dFx, dFy, dFz, dFw, intPow_one, hzero] using h 0 1 0 0
  · simpa [dFx, dFy, dFz, dFw, intPow_one, hzero] using h 0 0 1 0
  · simpa [dFx, dFy, dFz, dFw, intPow_one, hzero] using h 0 0 0 1

private theorem family_genus (m : Nat) (hm : 2 ≤ m) :
    2 * ((m - 1) * (m - 1)) + 2 * m =
        2 * m * 0 + 2 * m * (m - 1) + 2 ∧
    1 ≤ (m - 1) * (m - 1) ∧
    (m - 1) * (m - 1) < planeGenus (2 * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  refine ⟨by ring, Nat.mul_le_mul hn hn, ?_⟩
  unfold planeGenus
  have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have h2 : 2 * (n + 1) - 2 = n * 2 := by omega
  rw [h1, h2, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end OMA.S_mo_486151.Proof

open OMA.S_mo_486151.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_486151.main := by
  refine ⟨⟨?_, rigidity, ?_⟩, ?_, gradient, ?_, family_genus, ?_⟩
  · intro d gH g k R _ hk hgH hrh
    exact (genus_le_section gH g k R hk hrh).trans hgH
  · intro d gH g k R hd hk hgH hrh hdrop
    have hle := (genus_le_section gH g k R hk hrh).trans hgH
    by_cases hlt : g < OMA.S_mo_486151.planeGenus d
    · exact hlt
    · obtain ⟨hk1, _, hsection⟩ := rigidity d gH g k R hd hk hgH hrh (by omega)
      rcases hdrop with h | h <;> omega
  · intros
    rfl
  · intro m x y z w h
    exact h
  · decide
