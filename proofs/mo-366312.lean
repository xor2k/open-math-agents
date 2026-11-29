import OMAStatements.S_mo_366312
import Mathlib

/-!
Disproof of the uniqueness claim of MathOverflow 366312 at n = 10.

The greedy k-th subdiagonal for n = 10 is 1-2-3-4-7, and the pattern precolouring is the one
of answer 366440. The two completions of that answer (diagonal written as 0) are proper
9-edge colourings of K_10 extending it, and they differ in cell (0, 1): 6 versus 7.
All finite checks are done by decide +kernel.
-/

namespace OMA.P366312

open OMA.S_mo_366312

/-- Decidability of `Blocked` (a bounded existential). -/
instance instDecBlocked (n v col : ℕ) : Decidable (Blocked n v col) := by
  unfold Blocked; infer_instance

/-- The greedy k-th subdiagonal for n = 10. -/
def dd : ℕ → ℕ := fun t => [1, 2, 3, 4, 7].getD t 0

/-- First completion from answer 366440. -/
def MA : Matrix (Fin 10) (Fin 10) ℕ :=
  !![0, 6, 7, 3, 2, 1, 8, 4, 9, 5;
    6, 0, 8, 7, 3, 4, 2, 9, 5, 1;
    7, 8, 0, 5, 4, 2, 9, 3, 1, 6;
    3, 7, 5, 0, 9, 8, 6, 1, 4, 2;
    2, 3, 4, 9, 0, 5, 1, 6, 8, 7;
    1, 4, 2, 8, 5, 0, 3, 7, 6, 9;
    8, 2, 9, 6, 1, 3, 0, 5, 7, 4;
    4, 9, 3, 1, 6, 7, 5, 0, 2, 8;
    9, 5, 1, 4, 8, 6, 7, 2, 0, 3;
    5, 1, 6, 2, 7, 9, 4, 8, 3, 0]

/-- Second completion from answer 366440. -/
def MB : Matrix (Fin 10) (Fin 10) ℕ :=
  !![0, 7, 2, 6, 3, 1, 8, 4, 9, 5;
    7, 0, 8, 3, 4, 6, 2, 9, 5, 1;
    2, 8, 0, 5, 9, 4, 7, 3, 1, 6;
    6, 3, 5, 0, 8, 7, 9, 1, 4, 2;
    3, 4, 9, 8, 0, 5, 1, 6, 2, 7;
    1, 6, 4, 7, 5, 0, 3, 2, 8, 9;
    8, 2, 7, 9, 1, 3, 0, 5, 6, 4;
    4, 9, 3, 1, 6, 2, 5, 0, 7, 8;
    9, 5, 1, 4, 2, 8, 6, 7, 0, 3;
    5, 1, 6, 2, 7, 9, 4, 8, 3, 0]

theorem hd : IsGreedyDiag 10 dd := by
  unfold IsGreedyDiag; decide +kernel

theorem hA : IsProperColouring 10 (fun i j => MA i j) := by
  unfold IsProperColouring MA; decide +kernel

theorem hB : IsProperColouring 10 (fun i j => MB i j) := by
  unfold IsProperColouring MB; decide +kernel

theorem eA : Extends 10 dd (fun i j => MA i j) := by
  unfold Extends anti dd MA; decide +kernel

theorem eB : Extends 10 dd (fun i j => MB i j) := by
  unfold Extends anti dd MB; decide +kernel

end OMA.P366312

open OMA.P366312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366312.main) := by
  intro h
  have h01 := h 10 (by norm_num) ⟨5, by norm_num⟩ dd hd (fun i j => MA i j) (fun i j => MB i j)
    hA hB eA eB 0 1 (by decide)
  exact absurd h01 (by unfold MA MB; decide +kernel)
