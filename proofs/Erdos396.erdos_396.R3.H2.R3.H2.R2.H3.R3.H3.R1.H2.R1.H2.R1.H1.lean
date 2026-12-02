import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-! The factorial-square congruence determines the small-prime valuations of the factors. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  let f := (k + 1).factorial
  have hf : f ≠ 0 := Nat.factorial_ne_zero _
  have ha : 1 ≤ f.factorization p :=
    (hp.dvd_iff_one_le_factorization hf).mp (Nat.dvd_factorial hp.pos hpk)
  have hpower : p ^ (2 * f.factorization p) ∣ n + 1 := by
    apply dvd_trans _ hdiv
    have h := Nat.ordProj_dvd (f ^ 2) p
    simpa [Nat.factorization_pow, Finsupp.smul_apply] using h
  have hterm : ∀ i ∈ range (k + 1), (n - i).factorization p = (i + 1).factorization p := by
    intro i hi
    have hik := mem_range.mp hi
    have hsplit : n - i + (i + 1) = n + 1 := by omega
    let b := (i + 1).factorization p
    have hb : b ≤ f.factorization p :=
      (hp.pow_dvd_iff_le_factorization hf).mp
        ((Nat.ordProj_dvd (i + 1) p).trans (Nat.dvd_factorial (by omega) (by omega)))
    have hnext : p ^ (b + 1) ∣ n + 1 :=
      (pow_dvd_pow p (by omega)).trans hpower
    apply le_antisymm
    · by_contra! hlt
      have hd : p ^ (b + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hlt
      have h := Nat.dvd_sub hnext hd
      rw [← hsplit, Nat.add_sub_cancel_left] at h
      have hle : b + 1 ≤ b :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp h
      omega
    · apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
      have h := Nat.dvd_sub ((pow_dvd_pow p (Nat.le_succ b)).trans hnext)
        (Nat.ordProj_dvd (i + 1) p)
      simpa only [← hsplit, Nat.add_sub_cancel] using h
  have hsum : (∑ i ∈ range (k + 1), (i + 1).factorization p) = f.factorization p := by
    dsimp [f]
    rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply]
    exact fun i _ => Nat.succ_ne_zero i
  rw [Finset.sum_congr rfl hterm, hsum]
  exact (pow_dvd_pow p (by omega)).trans hpower
