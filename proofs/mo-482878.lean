import OMAStatements.S_mo_482878

open OMA.S_mo_482878

namespace OMA.Mo482878

def summands (n k : ℕ) : List ℚ :=
  (boxPartitions n k).map fun lam => glDim k (conjugate k lam) * spDim n lam

def chunkTotals : ℕ → ℕ → List ℕ
  | 1, 1 => [3]
  | 1, 2 => [8]
  | 1, 3 => [20]
  | 1, 4 => [48]
  | 2, 1 => [10]
  | 2, 2 => [80]
  | 2, 3 => [305, 255]
  | 2, 4 => [807, 2722, 55]
  | 3, 1 => [35]
  | 3, 2 => [470, 426]
  | 3, 3 => [1868, 6239, 10709]
  | 3, 4 => [5001, 31395, 114930, 100317, 92421]
  | 4, 1 => [126]
  | 4, 2 => [856, 9302, 594]
  | 4, 3 => [2685, 80343, 67058, 285987, 273559]
  | 4, 4 => [6149, 380929, 489346, 3329427, 5538533,
             1062146, 4926702, 12690868, 6372754, 4131530]
  | _, _ => []

def chunksMatch (xs : List ℚ) : List ℕ → Prop
  | [] => xs = []
  | v :: vs => (xs.take 7).sum = (v : ℚ) ∧ chunksMatch (xs.drop 7) vs

lemma sum_eq_of_chunks (xs : List ℚ) (vs : List ℕ) (h : chunksMatch xs vs) :
    xs.sum = (vs.sum : ℚ) := by
  induction vs generalizing xs with
  | nil =>
      change xs = [] at h
      subst xs
      rfl
  | cons v vs ih =>
      change (xs.take 7).sum = (v : ℚ) ∧ chunksMatch (xs.drop 7) vs at h
      calc
        xs.sum = ((xs.take 7) ++ (xs.drop 7)).sum := by
          rw [List.take_append_drop]
        _ = (xs.take 7).sum + (xs.drop 7).sum := List.sum_append
        _ = ((v :: vs).sum : ℚ) := by
          rw [h.1, ih _ h.2, List.sum_cons, Nat.cast_add]

end OMA.Mo482878

open OMA.Mo482878

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_482878.main := by
  intro n hn k hk
  obtain ⟨hn₁, hn₄⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hk₁, hk₄⟩ := Finset.mem_Icc.mp hk
  change (summands n k).sum = _
  have h : chunksMatch (summands n k) (chunkTotals n k) := by
    interval_cases n <;> interval_cases k <;>
      simp only [chunkTotals, chunksMatch] <;>
      and_intros <;> decide +kernel
  rw [sum_eq_of_chunks _ _ h]
  interval_cases n <;> interval_cases k <;> decide +kernel
