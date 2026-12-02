import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1
import Mathlib

namespace MyAux
lemma split (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib n.factorial = Nat.fib (n.factorial / 2) *
      (Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1)) := by
  have h2 : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  have hpos := Nat.factorial_pos n
  obtain ⟨m, hm⟩ := h2
  have hm1 : 1 ≤ m := by omega
  have e : n.factorial / 2 = m := by omega
  rw [e, hm]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := Nat.fib_two_mul (k + 1)
  have h3 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [show 2 * (k + 1) = 2 * (k + 1) from rfl, h, show k + 1 - 1 = k by omega]
  congr 1
  omega
end MyAux

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  unfold OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1
  intro h B
  obtain ⟨n, hB, hn, p, hp, hpp, hd⟩ := h B
  refine ⟨n, hB, p, hp, hpp, ?_⟩
  rw [MyAux.split n hn]
  rcases hd with hd | hd
  · exact Dvd.dvd.mul_right hd _
  · exact Dvd.dvd.mul_left hd _
