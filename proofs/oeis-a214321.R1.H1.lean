import OMAReductions.R_oeis_a214321_R1
import Mathlib

namespace OMA.A214321Prefix

open S_oeis_a214321

private structure ScanState where
  first : ℕ
  second : ℕ
  third : ℕ
  small : List ℕ

private def recordSmall (t : ℕ) (values : List ℕ) : List ℕ :=
  if t ≤ 933 then t :: values else values

private def step (s : ScanState) : ScanState :=
  let t := (s.third + s.first) / s.third.gcd s.first
  ⟨s.second, s.third, t, recordSmall t s.small⟩

/-- Match on the new term before using it in the next recurrence step. -/
private def withNat {α : Type} (t : ℕ) (f : ℕ → α) : α :=
  match t with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem withNat_eq {α : Type} (t : ℕ) (f : ℕ → α) : withNat t f = f t := by
  cases t <;> rfl

private def scan : ℕ → ScanState → ScanState
  | 0, s => s
  | n + 1, ⟨x, y, z, values⟩ =>
    withNat ((z + x) / z.gcd x) fun t =>
      if t ≤ 933 then scan n ⟨y, z, t, t :: values⟩ else scan n ⟨y, z, t, values⟩

private theorem scan_succ (n : ℕ) (s : ScanState) : scan (n + 1) s = scan n (step s) := by
  cases s
  rw [scan, withNat_eq, step, recordSmall]
  split <;> rfl

private theorem scan_add (m n : ℕ) (s : ScanState) : scan m (scan n s) = scan (n + m) s := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, scan]
  | succ n ih => rw [scan_succ n s, Nat.succ_add, scan_succ, ih]

private def scanBlocks (steps : ℕ) : ℕ → ScanState → ScanState
  | 0, s => s
  | blocks + 1, s => scan steps (scanBlocks steps blocks s)

private theorem scanBlocks_eq (steps blocks : ℕ) (s : ScanState) :
    scanBlocks steps blocks s = scan (blocks * steps) s := by
  induction blocks with
  | zero => rw [Nat.zero_mul, scanBlocks, scan]
  | succ blocks ih => rw [scanBlocks, ih, scan_add, Nat.succ_mul]

private def start : ScanState := ⟨1, 1, 1, [1]⟩

private theorem mem_recordSmall (t v : ℕ) (values : List ℕ) :
    v ∈ recordSmall t values ↔ (t ≤ 933 ∧ v = t) ∨ v ∈ values := by
  by_cases ht : t ≤ 933 <;> simp [recordSmall, ht]

/-- After `n` steps the state holds the triple at `n` and all small values through `n + 2`. -/
private theorem scan_spec (n : ℕ) :
    let s := scan n start
    s.first = a n ∧ s.second = a (n + 1) ∧ s.third = a (n + 2) ∧
      ∀ v, v ∈ s.small ↔ v ≤ 933 ∧ ∃ i < n + 3, a i = v := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro v
    change v ∈ [1] ↔ v ≤ 933 ∧ ∃ i < 3, a i = v
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by decide, 0, by decide, rfl⟩
    · rintro ⟨_, i, hi, he⟩
      interval_cases i <;> exact he.symm
  | succ n ih =>
    obtain ⟨hx, hy, hz, hmem⟩ := ih
    have hnext : ((scan n start).third + (scan n start).first) /
        (scan n start).third.gcd (scan n start).first = a (n + 3) := by
      rw [hz, hx]
      rfl
    have hstep : scan (n + 1) start = step (scan n start) := by
      rw [← scan_add, scan_succ]
      rfl
    dsimp only
    rw [hstep]
    refine ⟨hy, hz, hnext, ?_⟩
    intro v
    change v ∈ recordSmall _ (scan n start).small ↔ _
    rw [hnext, mem_recordSmall, hmem]
    constructor
    · rintro (⟨hv, rfl⟩ | ⟨hv, i, hi, he⟩)
      · exact ⟨hv, n + 3, by omega, rfl⟩
      · exact ⟨hv, i, by omega, he⟩
    · rintro ⟨hv, i, hi, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < (n + 3).succ from hi) with hi | rfl
      · exact Or.inr ⟨hv, i, hi, he⟩
      · exact Or.inl ⟨he.symm ▸ hv, he.symm⟩

private def knownTerms : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 17, 22, 25, 28, 36, 37, 38, 43, 44, 47, 49, 54, 57, 60, 65,
    70, 73, 75, 78, 80, 87, 105, 109, 112, 115, 137, 143, 147, 174, 179, 180, 184, 187, 206, 216,
    244, 253, 259, 295, 301, 334, 376, 393, 442, 727, 933]

private theorem mem_knownTerms (v : ℕ) : v ∈ knownTerms ↔ v ∈ known := by
  simp [knownTerms, known]

private def check (s : ScanState) : Bool :=
  ((s.first % 2 == 0) && (s.second % 2 == 1) && (s.third % 2 == 0)) &&
    (s.small.all knownTerms.contains && knownTerms.all s.small.contains)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked : check (scanBlocks 100 100 start) = true := by
  decide +kernel

theorem finite_check : R_oeis_a214321_R1.H1 := by
  have hcheck := checked
  rw [scanBlocks_eq] at hcheck
  change check (scan 10000 start) = true at hcheck
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hcheck
  obtain ⟨⟨⟨hx0, hy1⟩, hz0⟩, hsub, hsup⟩ := hcheck
  obtain ⟨hx, hy, hz, hmem⟩ := scan_spec 10000
  refine ⟨?_, ?_⟩
  · ext v
    change (v ≤ 933 ∧ ∃ i < 10003, a i = v) ↔ v ∈ known
    rw [← hmem v, ← mem_knownTerms v]
    exact ⟨hsub v, hsup v⟩
  · exact ⟨hx ▸ hx0, hy ▸ hy1, hz ▸ hz0⟩

end OMA.A214321Prefix

theorem OMA.solution : OMA.R_oeis_a214321_R1.H1 := OMA.A214321Prefix.finite_check
