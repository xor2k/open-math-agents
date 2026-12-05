import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
open scoped BigOperators

private def unitaryProduct (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)

private lemma factorization_mul_at_primeFactor {x y p : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y) (hp : p ∈ x.primeFactors) :
    (x * y).factorization p = x.factorization p := by
  have hnot : ¬ p ∣ y := by
    intro hpy
    exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.dvd_of_mem_primeFactors hp) hpy hxy
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

private lemma unitaryProduct_mul {x y : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y) :
    unitaryProduct (x * y) = unitaryProduct x * unitaryProduct y := by
  unfold unitaryProduct
  rw [hxy.primeFactors_mul, Finset.prod_union hxy.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_mul_at_primeFactor hx hy hxy hp]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.mul_comm x y, factorization_mul_at_primeFactor hy hx hxy.symm hp]

private lemma unitaryProduct_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    unitaryProduct (p ^ k) = p ^ k + 1 := by
  unfold unitaryProduct
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton,
    Nat.factorization_pow_self hp]

private lemma two_mul_le_unitaryProduct {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 * n ≤ unitaryProduct n := by
  let U := insert n (Erdos1052.properUnitaryDivisors n)
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have hself : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ U, d) = 2 * n := by
    dsimp only [U]
    rw [Finset.sum_insert hself, hn.1, two_mul]
  have hdata : ∀ d ∈ U, d ≠ 0 ∧ d ∣ n ∧ d.Coprime (n / d) := by
    intro d hd
    change d ∈ insert n (Erdos1052.properUnitaryDivisors n) at hd
    rcases Finset.mem_insert.mp hd with heq | hd
    · subst d
      exact ⟨hn0, dvd_rfl, by rw [Nat.div_self hn.2]; exact Nat.coprime_one_right n⟩
    · simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
      exact ⟨by omega, hd.2.1, hd.2.2⟩
  let weight (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ n.factorization p
  have hrepr : ∀ d ∈ U, d = weight d.primeFactors := by
    intro d hd
    obtain ⟨hd0, hdiv, hc⟩ := hdata d hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdiv
    have hquot : n / d ≠ 0 := by
      intro hz
      exact hn0 (by simpa [hz] using hmul.symm)
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Nat.prod_primeFactors_pow_factorization hd0
      _ = weight d.primeFactors := by
        unfold weight
        apply Finset.prod_congr rfl
        intro p hp
        have hfac : n.factorization p = d.factorization p :=
          (congrArg (fun t : ℕ => t.factorization p) hmul.symm).trans
            (factorization_mul_at_primeFactor hd0 hquot hc hp)
        rw [hfac]
  have hinj : Set.InjOn Nat.primeFactors (↑U : Set ℕ) := by
    intro d hd e he hde
    exact (hrepr d hd).trans ((congrArg weight hde).trans (hrepr e he).symm)
  have hsubset : U.image Nat.primeFactors ⊆ n.primeFactors.powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (hdata d hd).2.1 hn0)
  rw [← hsum]
  unfold unitaryProduct
  rw [Finset.prod_add_one]
  change (∑ d ∈ U, d) ≤ ∑ s ∈ n.primeFactors.powerset, weight s
  calc
    (∑ d ∈ U, d) = ∑ s ∈ U.image Nat.primeFactors, weight s := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hrepr
    _ ≤ ∑ s ∈ n.primeFactors.powerset, weight s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)

private lemma unitary_deficit_bound {D A B m S : ℕ}
    (hA : 6 * D + 1 ≤ A) (hB : 6 * D + 1 ≤ B) (hm : 0 < m)
    (hprod : 2 * (A * B * m) ≤ (A + 1) * (B + 1) * S) :
    D * (2 * m - S) < m := by
  by_cases hS : S ≤ 2 * m
  · have hApos : 0 < A := by omega
    have hBpos : 0 < B := by omega
    have hfirst := Nat.mul_le_mul_right A hB
    have hsecond := Nat.mul_le_mul_right B hA
    have hthird : 6 * D + 1 ≤ A * B :=
      hA.trans (Nat.le_mul_of_pos_right A hBpos)
    have hsum : (6 * D + 1) * (A + B + 1) ≤ 3 * (A * B) := by
      nlinarith only [hfirst, hsecond, hthird]
    have hcoef : D * (A + B + 1) * 2 < A * B := by
      nlinarith only [hsum, hApos, hBpos]
    have hbalance := congrArg (fun t : ℕ => A * B * t) (Nat.sub_add_cancel hS)
    have hgap : A * B * (2 * m - S) ≤ (A + B + 1) * S := by
      nlinarith only [hbalance, hprod]
    have hscaled : A * B * (D * (2 * m - S)) < A * B * m := by
      calc
        A * B * (D * (2 * m - S)) = D * (A * B * (2 * m - S)) := by ring
        _ ≤ D * ((A + B + 1) * S) := Nat.mul_le_mul_left D hgap
        _ = (D * (A + B + 1)) * S := by ring
        _ ≤ (D * (A + B + 1)) * (2 * m) := Nat.mul_le_mul_left _ hS
        _ = (D * (A + B + 1) * 2) * m := by ring
        _ < A * B * m := Nat.mul_lt_mul_of_pos_right hcoef hm
    exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_left (A * B) h)) hscaled)
  · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hS)), mul_zero]
    exact hm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H1 := by
  intro D
  refine ⟨6 * D + 1, ?_⟩
  intro a b m ha hb hm hc hperfect
  change D * (2 * m - unitaryProduct m) < m
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hA0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hB0 : (3 : ℕ) ^ b ≠ 0 := pow_ne_zero _ (by decide)
  have hm₂ : m.Coprime 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hc
  have hm₃ : m.Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hc
  have hAB : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  have hABm : Nat.Coprime (2 ^ a * 3 ^ b) m :=
    (Nat.Coprime.mul_right (hm₂.pow_right a) (hm₃.pow_right b)).symm
  have hprod := two_mul_le_unitaryProduct hperfect
  rw [unitaryProduct_mul (mul_ne_zero hA0 hB0) (Nat.ne_of_gt hm) hABm,
    unitaryProduct_mul hA0 hB0 hAB,
    unitaryProduct_prime_pow Nat.prime_two ha0,
    unitaryProduct_prime_pow Nat.prime_three hb0] at hprod
  have hA : 6 * D + 1 ≤ 2 ^ a := ha.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hB : 6 * D + 1 ≤ 3 ^ b :=
    hb.trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
  exact unitary_deficit_bound hA hB hm hprod
