import OMAStatements.S_mo_331720
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt

open ArithmeticFunction Finset

namespace HigherPowers

private lemma triangle (N : ℕ) (t : ℝ) :
    ‖∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Prime n),
      (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
      ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hn']
  simp [Complex.mul_im]

private lemma group_bound (N p : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N)
    (s : Finset ℕ) (hs : ∀ n ∈ s, IsPrimePow n ∧ n ≤ N) :
    (∑ n ∈ s.filter (fun n => n.minFac = p), Λ n) ≤ Real.log N := by
  have hpos : 0 < p ^ Nat.log p N := pow_pos hp _
  calc
    _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hm, he⟩ := mem_filter.mp hn
      obtain ⟨hpow, hle⟩ := hs n hm
      have hp' : 1 < p := he ▸ (Nat.minFac_prime hpow.ne_one).one_lt
      have heq : p ^ n.factorization n.minFac = n := by
        rw [← he, hpow.minFac_pow_factorization_eq]
      refine Nat.mem_divisors.mpr ⟨?_, hpos.ne'⟩
      exact heq ▸ pow_dvd_pow p (Nat.le_log_of_pow_le hp' (heq.le.trans hle))
    _ = Real.log (↑(p ^ Nat.log p N) : ℝ) := vonMangoldt_sum
    _ ≤ Real.log N := Real.log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr (Nat.pow_log_le_self p (Nat.ne_of_gt hN)))

private lemma bound (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let a := (Icc 1 N).filter (fun n => ¬ Nat.Prime n)
  let s := a.filter IsPrimePow
  have hs : ∀ n ∈ s, IsPrimePow n ∧ n ≤ N := by
    intro n hn
    obtain ⟨ha, hpow⟩ := mem_filter.mp hn
    exact ⟨hpow, (mem_Icc.mp (mem_filter.mp ha).1).2⟩
  have hmap : ∀ n ∈ s, n.minFac ∈ Icc 1 (Nat.sqrt N) := by
    intro n hn
    obtain ⟨hpow, hle⟩ := hs n hn
    have hnp := (mem_filter.mp (mem_filter.mp hn).1).2
    refine mem_Icc.mpr ⟨(Nat.minFac_prime hpow.ne_one).pos, ?_⟩
    by_contra h
    apply hnp
    refine Nat.prime_def_le_sqrt.mpr ⟨?_, fun m hm hml hd => ?_⟩
    · have := hpow.ne_zero
      have := hpow.ne_one
      omega
    · exact h ((Nat.minFac_le_of_dvd hm hd).trans (hml.trans (Nat.sqrt_le_sqrt hle)))
  calc
    _ = ∑ n ∈ s, Λ n := by
      symm
      refine sum_subset (filter_subset IsPrimePow a) ?_
      intro n hn hns
      have h : ¬ IsPrimePow n := fun h => hns (mem_filter.mpr ⟨hn, h⟩)
      rw [vonMangoldt_apply, if_neg h]
    _ = ∑ p ∈ Icc 1 (Nat.sqrt N), ∑ n ∈ s.filter (fun n => n.minFac = p), Λ n :=
      (sum_fiberwise_of_maps_to hmap vonMangoldt).symm
    _ ≤ ∑ _p ∈ Icc 1 (Nat.sqrt N), Real.log N :=
      sum_le_sum fun p hp => group_bound N p (mem_Icc.mp hp).1 hN s hs
    _ = (Nat.sqrt N : ℝ) * Real.log N := by simp [Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.nat_sqrt_le_real_sqrt
      (Real.log_nonneg (by exact_mod_cast hN))

end HigherPowers

theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  exact ⟨HigherPowers.triangle, HigherPowers.bound,
    fun N t hN => (HigherPowers.triangle N t).trans (HigherPowers.bound N hN)⟩
