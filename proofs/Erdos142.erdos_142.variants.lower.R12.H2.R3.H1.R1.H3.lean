import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H3 := by
  unfold H3
  intro k A hA w b hw hb hbound hsum
  have card_le_r (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
      (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
      S.card ≤ Erdos142.r k N := by
    change S.card ≤ Set.IsAPOfLengthFree.maxCard k N
    unfold Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ?_
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro m ⟨T, hT, _, rfl⟩
      exact Finset.card_le_card hT
    · exact ⟨S, hS, hfree, rfl⟩
  let B := A.erase 0
  let J := B.image (Nat.log 2)
  let shell (j : ℕ) := B.filter (fun n => Nat.log 2 n = j)
  have shell_bounds (j n : ℕ) (hn : n ∈ shell j) :
      2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
    have hm : n ∈ B ∧ Nat.log 2 n = j := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hm.1
    rw [← hm.2]
    exact ⟨Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self Nat.one_lt_two n⟩
  have shell_sum_le (j : ℕ) :
      (∑ n ∈ shell j, w n) ≤ b j * (Erdos142.r k (2 ^ (j + 1)) : ℝ) := by
    have hcard : (shell j).card ≤ Erdos142.r k (2 ^ (j + 1)) := by
      apply card_le_r
      · intro n hn
        obtain ⟨hlo, hhi⟩ := shell_bounds j n hn
        have hpos : 0 < (2 : ℕ) ^ j := by positivity
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hpos.trans_le hlo), hhi.le⟩
      · intro t ht hap
        refine hA t ?_ hap
        intro n hn
        have hnShell : n ∈ shell j := ht hn
        have hnB : n ∈ B := (Finset.mem_filter.mp hnShell).1
        exact Finset.mem_of_mem_erase hnB
    calc
      (∑ n ∈ shell j, w n) ≤ ∑ _n ∈ shell j, b j := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hlo, hhi⟩ := shell_bounds j n hn
        exact hbound j n hlo hhi
      _ = b j * ((shell j).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ b j * (Erdos142.r k (2 ^ (j + 1)) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (hb j)
  calc
    (∑ n ∈ A, w n) = ∑ n ∈ B, w n := by
      symm
      refine Finset.sum_subset (Finset.erase_subset 0 A) ?_
      intro n hn hnB
      by_cases hz : n = 0
      · subst n
        exact hw
      · exact (hnB (Finset.mem_erase.mpr ⟨hz, hn⟩)).elim
    _ = ∑ j ∈ J, ∑ n ∈ shell j, w n := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := B) (t := J) (g := Nat.log 2)
        (fun n hn => Finset.mem_image_of_mem (Nat.log 2) hn) w
    _ ≤ ∑ j ∈ J, b j * (Erdos142.r k (2 ^ (j + 1)) : ℝ) :=
      Finset.sum_le_sum (fun j _ => shell_sum_le j)
    _ ≤ ∑' j, b j * (Erdos142.r k (2 ^ (j + 1)) : ℝ) :=
      hsum.sum_le_tsum J (fun j _ => mul_nonneg (hb j) (Nat.cast_nonneg _))
