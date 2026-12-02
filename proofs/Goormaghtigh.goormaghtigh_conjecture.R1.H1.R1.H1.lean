import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
import Mathlib

namespace OMAH_Go

lemma rep3 (x : ℕ) : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]; ring

lemma geom (z n : ℕ) : Goormaghtigh.repunit (z + 1) n * z + 1 = (z + 1) ^ n := by
  induction n with
  | zero => simp [Goormaghtigh.repunit]
  | succ n ih =>
    unfold Goormaghtigh.repunit at ih ⊢
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]; ring

lemma ge4 (y j : ℕ) : y ^ 3 + y ^ 2 + y + 1 ≤ Goormaghtigh.repunit y (j + 4) := by
  have h : ∑ i ∈ Finset.range 4, y ^ i ≤ ∑ i ∈ Finset.range (j + 4), y ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have h4 : ∑ i ∈ Finset.range 4, y ^ i = y ^ 3 + y ^ 2 + y + 1 := by
    simp [Finset.sum_range_succ]; ring
  unfold Goormaghtigh.repunit; omega

end OMAH_Go

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1
  intro h x y n hx hy hxy hn ho he
  obtain ⟨m, rfl⟩ := ho
  rw [OMAH_Go.rep3] at he ⊢
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [show 2 * 1 + 1 = 3 by rfl, OMAH_Go.rep3] at he
    exfalso
    rcases Nat.lt_or_ge x y with hl | hl
    · nlinarith
    · rcases Nat.eq_or_lt_of_le hl with hq | hq
      · exact hxy hq.symm
      · nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h4 := OMAH_Go.ge4 y (2 * k + 1)
    rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by ring, ← he] at h4
    have hyx : y < x := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    have hg := OMAH_Go.geom z (2 * (k + 2) + 1)
    rw [← he, show 2 * (k + 2) + 1 = 2 * k + 5 by ring] at hg
    rcases h x (z + 1) k hy hyx (by simpa using hg) with h5 | h90
    · subst h5; norm_num
    · subst h90; norm_num
