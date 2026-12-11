import OMAStatements.S_mo_423859
import Mathlib

namespace OMA.Helper423859

def cc (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | k+1 => a (k+1) - a k

theorem tele (a : ℕ → ℕ) (m : ℕ) (h : ∀ j, j < m → a j ≤ a (j+1)) :
    ∑ j ∈ Finset.range (m+1), cc a j = a m := by
  induction m with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => h j (by omega))]
    have h1 := h n (by omega)
    have h2 : cc a (n+1) = a (n+1) - a n := rfl
    rw [h2]
    omega

end OMA.Helper423859

theorem OMA.solution : type_of% @OMA.S_mo_423859.main := by
  intro d a
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hc i hi, hc (d-i) (by omega)]
      have e : min (d-i) (d-(d-i)) = min i (d-i) := by omega
      rw [e]
    · rw [hc i (by omega), hc (i+1) (by omega)]
      have e1 : min i (d-i) = i := by omega
      have e2 : min (i+1) (d-(i+1)) = i+1 := by omega
      rw [e1, e2, Finset.sum_range_succ _ (i+1)]
      exact Nat.le_add_right _ _
  · rintro ⟨hs, hm⟩
    refine ⟨OMA.Helper423859.cc a, fun i hi => ?_⟩
    have ht := OMA.Helper423859.tele a (min i (d-i)) (fun j hj => hm j (by omega))
    refine Eq.trans ?_ ht.symm
    by_cases h : i ≤ d - i
    · rw [show min i (d-i) = i by omega]
    · rw [show min i (d-i) = d-i by omega]
      exact hs i hi
