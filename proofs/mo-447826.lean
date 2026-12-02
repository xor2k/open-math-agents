import OMAStatements.S_mo_447826
import Mathlib

namespace Helper447826
open OMA.S_mo_447826

def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : n.choose k = ch n k := Nat.choose_eq_descFactorial_div_factorial n k

def alpha' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-432 : ℤ) ^ (n - j) * ((ch n j * ch (3 * j) j * ch (6 * j) (3 * j) : ℕ) : ℤ)
def beta' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-64 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (4 * j) (2 * j) : ℕ) : ℤ)
def gamma' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-27 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (3 * j) j : ℕ) : ℤ)
def delta' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-16 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (2 * j) j : ℕ) : ℤ)

theorem a_eq : alpha = alpha' := by funext n; simp only [alpha, alpha', ch_eq]
theorem b_eq : beta = beta' := by funext n; simp only [beta, beta', ch_eq]
theorem g_eq : gamma = gamma' := by funext n; simp only [gamma, gamma', ch_eq]
theorem d_eq : delta = delta' := by funext n; simp only [delta, delta', ch_eq]

def chk (n : ℕ) : Bool :=
  decide ((((n : ℤ) + 1) ^ 3 * alpha' (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha' n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha' (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * beta' (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta' n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta' (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * gamma' (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma' n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma' (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * delta' (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta' n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta' (n - 1)))

theorem chk_all : ∀ n ∈ Finset.range 40, chk n = true := by decide +kernel

theorem mainAux : ∀ n ∈ Finset.range 40,
    (((n : ℤ) + 1) ^ 3 * alpha (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * beta (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * gamma (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * delta (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta (n - 1)) := by
  intro n hn
  have := chk_all n hn
  rw [a_eq, b_eq, g_eq, d_eq]
  simpa [chk] using this


end Helper447826

theorem OMA.solution : type_of% @OMA.S_mo_447826.main := Helper447826.mainAux
