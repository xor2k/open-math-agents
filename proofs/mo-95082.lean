import OMAStatements.S_mo_95082
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_95082

namespace OMA.S_mo_95082.Helper

lemma countFin_eq_sum : ∀ (N : Nat) (p : Fin N → Bool),
    countFin N p = ∑ i : Fin N, if p i then 1 else 0
  | 0, _ => rfl
  | n + 1, p => by
    rw [countFin, countFin_eq_sum n, Fin.sum_univ_castSucc, Nat.add_comm]
    rfl

variable {N : Nat} (c : Fin N → Fin N) (r : Fin N → Bool)

lemma pairing (hc : ∀ i, c (c i) = i) :
    realTypeCount N c r + quatTypeCount N c r + 2 * complexPairCount N c = N := by
  let e : Fin N ≃ Fin N := ⟨c, c, hc, hc⟩
  have swap : countFin N (fun i => decide ((c i).val < i.val)) = complexPairCount N c := by
    unfold complexPairCount
    rw [countFin_eq_sum, countFin_eq_sum]
    simpa only [e, Equiv.coe_fn_mk, hc] using
      (Equiv.sum_comp e (fun i => if decide (i.val < (c i).val) then 1 else 0))
  have twice : 2 * complexPairCount N c =
      complexPairCount N c + countFin N (fun i => decide ((c i).val < i.val)) := by
    rw [swap, two_mul]
  rw [twice]
  unfold realTypeCount quatTypeCount complexPairCount
  simp only [countFin_eq_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin N, (1 : Nat) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : c i = i
      · cases hr : r i <;> simp [h, hr]
      · have hv : (c i).val ≠ i.val := fun he => h (Fin.ext he)
        rcases lt_or_gt_of_ne hv with hl | hg
        · simp [h, hl, Nat.not_lt_of_ge hl.le]
        · simp [h, hg, Nat.not_lt_of_ge hg.le]
    _ = N := by simp

lemma rank_one (k : Nat) (hk : 1 ≤ k) :
    kTheoryRankGroupRing N c r (4 * k + 1) =
      realTypeCount N c r + quatTypeCount N c r + complexPairCount N c := by
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
    show 2 ≤ 4 * k + 1 by omega, show (4 * k + 1) % 4 = 1 by omega]

lemma rank_three (k : Nat) :
    kTheoryRankGroupRing N c r (4 * k + 3) = complexPairCount N c := by
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
    show 2 ≤ 4 * k + 3 by omega, show (4 * k + 3) % 4 = 3 by omega]

def c3Conj : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

end OMA.S_mo_95082.Helper

open OMA.S_mo_95082.Helper

theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨fun _ c r => pairing c r, ?_, ?_, ?_, ?_, ?_⟩
  · intro N c r hc
    constructor
    · intro n hn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;>
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]
    · intro k hk
      rw [rank_one c r k hk, rank_three, Nat.add_assoc, ← two_mul]
      exact pairing c r hc
  · intro n hn
    simp [kTheoryRankGroupRing, realTypeCount, quatTypeCount, complexPairCount,
      borelRealFactorRank, borelComplexFactorRank, countFin, hn]
  · intro N c r k hc hex
    obtain ⟨i, _, _⟩ := hex
    have hi := i.isLt
    have hp := pairing c r hc
    rw [rank_three]
    omega
  · intro N c r k hc
    rw [rank_three, complexPairCount, countFin_eq_sum, Finset.sum_eq_zero_iff]
    constructor
    · intro h i
      have hi : ¬ (i.val < (c i).val) := by
        simpa using h i (Finset.mem_univ i)
      have hj : ¬ ((c i).val < i.val) := by
        simpa [hc i] using h (c i) (Finset.mem_univ (c i))
      exact Fin.ext (by omega)
    · intro h i _
      simp [h i]
  · refine ⟨c3Conj, fun _ => true, by decide, ⟨0, rfl, rfl⟩, ?_⟩
    intro k hk
    rw [rank_one _ _ k hk, rank_three]
    decide
