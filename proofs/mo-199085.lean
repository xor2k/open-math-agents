import OMAStatements.S_mo_199085
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_199085

theorem OMA.solution : type_of% @OMA.S_mo_199085.main := by
  classical
  intro C₁ C₂ A₁ A₂ step h₁ h₂
  let A : ℕ → Set (List Bool) := fun i => if i % 2 = 0 then A₁ else A₂
  let C : ℕ → Set (List Bool) := fun i => if i % 2 = 0 then C₁ (i / 2) else C₂ (i / 2)
  have diff (i N : ℕ) :
      ∃ w : List Bool, N ≤ w.length ∧ ¬ (w ∈ A i ↔ w ∈ C i) := by
    have h : ¬ FiniteVariant (A i) (C i) := by
      by_cases e : i % 2 = 0
      · simpa [A, C, e] using h₁ (i / 2)
      · simpa [A, C, e] using h₂ (i / 2)
    by_contra hn
    apply h
    refine ⟨N, fun w hw => ?_⟩
    exact Classical.byContradiction fun hd => hn ⟨w, hw, hd⟩
  choose w hw hd using diff
  let n : ℕ → ℕ := Nat.rec 0 fun i N => max (step N) ((w i N).length + 1)
  have upper (i : ℕ) : (w i (n i)).length < n (i + 1) :=
    Nat.lt_of_succ_le (le_max_right _ _)
  have mono : StrictMono n :=
    strictMono_nat_of_lt_succ fun i => lt_of_le_of_lt (hw i (n i)) (upper i)
  let L : Set (List Bool) :=
    {v | ∃ i, n i ≤ v.length ∧ v.length < n (i + 1) ∧ v ∈ A i}
  have gate (i : ℕ) (v : List Bool) (lo : n i ≤ v.length) (hi : v.length < n (i + 1)) :
      v ∈ L ↔ v ∈ A i := by
    constructor
    · rintro ⟨j, lj, hj, hv⟩
      have hji : j < i + 1 := mono.lt_iff_lt.mp (lt_of_le_of_lt lj hi)
      have hij : i < j + 1 := mono.lt_iff_lt.mp (lt_of_le_of_lt lo hj)
      have eq : j = i := by omega
      exact eq ▸ hv
    · exact fun hv => ⟨i, lo, hi, hv⟩
  have diag (i : ℕ) : L ≠ C i := by
    intro he
    apply hd i (n i)
    rw [← he]
    exact (gate i _ (hw i (n i)) (upper i)).symm
  refine ⟨n, L, rfl, mono, fun i => le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro k v lo hi
    simpa [A, show 2 * k % 2 = 0 by omega] using gate (2 * k) v lo hi
  · intro k v lo hi
    simpa [A, show (2 * k + 1) % 2 ≠ 0 by omega] using gate (2 * k + 1) v lo hi
  · intro k
    simpa [C, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega] using diag (2 * k)
  · intro k
    simpa [C, show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k + 1) / 2 = k by omega]
      using diag (2 * k + 1)
