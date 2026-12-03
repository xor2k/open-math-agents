import OMAStatements.S_mo_159370
import Mathlib

open OMA.S_mo_159370
open Filter Asymptotics

namespace OMA.S_mo_159370

def alternatingSeq (p : ℕ) : Seq :=
  ⟨fun n => if n % 2 = p then (n + 1) * n else n, by
    refine tendsto_atTop_atTop.mpr ?_
    intro k
    refine ⟨k, ?_⟩
    intro n hn
    change k ≤ (if n % 2 = p then (n + 1) * n else n)
    split
    · exact hn.trans (Nat.le_mul_of_pos_left n (by omega))
    · exact hn⟩

lemma alternatingSeq_not_leO {p q : ℕ} (hp : p < 2) (hpq : p ≠ q) :
    ¬ leO (alternatingSeq p) (alternatingSeq q) := by
  intro h
  unfold leO at h
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨M, hM⟩ := exists_nat_gt C
  let n : ℕ := 2 * (N + M + 1) + p
  have hnN : N ≤ n := by
    dsimp only [n]
    omega
  have hMn : M < n := by
    dsimp only [n]
    omega
  have hnp : n % 2 = p :=
    (Nat.mul_add_mod 2 (N + M + 1) p).trans (Nat.mod_eq_of_lt hp)
  have hnq : n % 2 ≠ q := by
    rw [hnp]
    exact hpq
  have hbound := hN n hnN
  change ‖((if n % 2 = p then (n + 1) * n else n : ℕ) : ℝ)‖ ≤
    C * ‖((if n % 2 = q then (n + 1) * n else n : ℕ) : ℝ)‖ at hbound
  simp only [if_pos hnp, if_neg hnq, Real.norm_natCast] at hbound
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hbound
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le M) hMn)
  have hMnReal : (M : ℝ) < (n : ℝ) := by
    exact_mod_cast hMn
  have hCn : C < (n : ℝ) + 1 := by
    linarith only [hM, hMnReal]
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hCn hnpos)

end OMA.S_mo_159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, order, wf, φ, _, hφ⟩
  letI : LinearOrder ι := order
  letI : WellFoundedLT ι := wf
  rcases le_total (φ (alternatingSeq 0)) (φ (alternatingSeq 1)) with hab | hba
  · exact alternatingSeq_not_leO (p := 0) (q := 1) (by omega) (by omega)
      ((hφ _ _).mpr hab)
  · exact alternatingSeq_not_leO (p := 1) (q := 0) (by omega) (by omega)
      ((hφ _ _).mpr hba)
