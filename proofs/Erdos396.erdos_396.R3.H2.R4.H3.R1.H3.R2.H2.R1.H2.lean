import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1
import Mathlib

open OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1.H2 := by
  intro p e m hp S hS
  letI : Fact p.Prime := ⟨hp⟩
  let n := p ^ e * m
  let b := Nat.log p (n + n) + 1
  let T : Finset ℕ :=
    (Finset.Ico 1 b).filter (fun k => p ^ k ≤ n % p ^ k + n % p ^ k)
  have hb : Nat.log p (n + n) < b := Nat.lt_succ_self _
  have hsubset : S.image (fun j => e + j) ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjne : j ≠ 0 := by
      intro hz
      have h : (1 : ℕ) ≤ 0 := by
        simpa only [hz, pow_zero, Nat.mod_one, Nat.mul_zero] using hS j hj
      omega
    have hcarry : p ^ (e + j) ≤ n % p ^ (e + j) + n % p ^ (e + j) := by
      dsimp only [n]
      rw [pow_add, Nat.mul_mod_mul_left, ← Nat.mul_add]
      exact Nat.mul_le_mul_left (p ^ e) (by simpa only [two_mul] using hS j hj)
    have hpow : p ^ (e + j) ≤ n + n :=
      hcarry.trans (Nat.add_le_add (Nat.mod_le n _) (Nat.mod_le n _))
    have hjlt : e + j < b := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpow)
    change e + j ∈ (Finset.Ico 1 b).filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjlt⟩, hcarry⟩
  have hinj : Function.Injective (fun j : ℕ => e + j) := by
    intro i j hij
    exact Nat.add_left_cancel hij
  have hcard : S.card ≤ T.card := by
    simpa only [Finset.card_image_of_injective S hinj] using Finset.card_le_card hsubset
  change p ^ S.card ∣ n.centralBinom
  first
  | apply (multiplicity_dvd_iff_le (p := p) (Nat.centralBinom_ne_zero n)).2
  | apply (padicValNat_dvd_iff_le (p := p) (Nat.centralBinom_ne_zero n)).2
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  first
  | rw [multiplicity_choose' (n := n) (k := n) hb]
  | rw [padicValNat_choose' (n := n) (k := n) hb]
  exact hcard
