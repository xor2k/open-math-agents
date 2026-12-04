import OMAStatements.S_oeis_a176042

open OMA.S_oeis_a176042

namespace OMA.A176042Proof

def cycleRow (hi : Nat) (prev : Array Nat) : Nat → Array Nat
  | 0 => #[1]
  | s + 1 =>
    let row := cycleRow hi prev s
    row.push (prev[s + 1]?.getD 0 +
      if hi ≤ s + 1 then row[s + 1 - hi]?.getD 0 else 0)

lemma cycleRow_size (hi : Nat) (prev : Array Nat) (s : Nat) :
    (cycleRow hi prev s).size = s + 1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [cycleRow, ih]

lemma cycleRow_correct (hi : Nat) (hhi : 3 ≤ hi) (prev : Array Nat)
    (bound : Nat) (hp : ∀ k ≤ bound, prev[k]?.getD 0 = cnt (hi - 1) k) :
    ∀ s ≤ bound, ∀ k ≤ s, (cycleRow hi prev s)[k]?.getD 0 = cnt hi k := by
  intro s
  induction s with
  | zero =>
    intro hs k hk
    have e : k = 0 := by omega
    subst k
    simp [cycleRow, cnt]
  | succ s ih =>
    intro hs k hk
    have hs' : s ≤ bound := by omega
    by_cases h : k ≤ s
    · have h' : k < s + 1 := by omega
      simpa [cycleRow, Array.getElem?_push, cycleRow_size, Nat.ne_of_lt h'] using ih hs' k h
    · have e : k = s + 1 := by omega
      subst k
      simp only [cycleRow, Array.getElem?_push, cycleRow_size]
      rw [hp _ hs]
      conv_rhs => rw [cnt]
      by_cases hh : hi ≤ s + 1
      · have hk' : s + 1 - hi ≤ s := by omega
        rw [if_pos hh, ih hs' _ hk']
        simp [show ¬ hi < 3 by omega,
          show ¬ s + 1 < hi by omega]
      · simp [hh, show ¬ hi < 3 by omega,
          show s + 1 < hi by omega]

def cycleTable (bound : Nat) : Nat → Array Nat
  | 0 => #[1]
  | hi + 1 =>
    if hi + 1 < 3 then #[1] else cycleRow (hi + 1) (cycleTable bound hi) bound

lemma cycleTable_correct (bound hi : Nat) (k : Nat) (hk : k ≤ bound) :
    (cycleTable bound hi)[k]?.getD 0 = cnt hi k := by
  induction hi generalizing k with
  | zero =>
    cases k <;> simp [cycleTable, cnt]
  | succ hi ih =>
    rw [cycleTable]
    split
    · rename_i h
      cases k <;> simp [cnt, h]
    · rename_i h
      apply cycleRow_correct (hi + 1) (by omega) _ bound _ bound (Nat.le_refl _) k hk
      intro j hj
      simpa using ih j hj

def cycleAnswer (n : Nat) : Nat :=
  let s := if n % 2 = 1 then n * (n - 1) / 2 else n * (n - 2) / 2
  (cycleTable s n)[s]?.getD 0

lemma cycleAnswer_correct (n : Nat) : cycleAnswer n = a n := by
  simp only [cycleAnswer, cycleTable_correct _ _ _ (Nat.le_refl _), a]
  split <;> rfl

end OMA.A176042Proof

open OMA.A176042Proof

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  simp only [← cycleAnswer_correct]
  repeat' apply And.intro
  all_goals
    norm_num [cycleAnswer, cycleTable]
    try conv in (cycleRow 5 _ _) => cbv
    try conv in (cycleRow 8 _ _) => cbv
    try conv in (cycleRow 11 _ _) => cbv
    try conv in (cycleRow 14 _ _) => cbv
    try conv in (cycleRow 16 _ _) => cbv
    cbv
