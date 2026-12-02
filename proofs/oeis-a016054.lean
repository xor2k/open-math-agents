import OMAStatements.S_oeis_a016054
import Mathlib
open Filter Topology
namespace H016054
open OMA.S_oeis_a016054
lemma pv4 : primeValues 4 = {5} := by
  ext v
  simp only [primeValues, repunit, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, p, hp, -, he⟩
    by_cases h2 : p = 2
    · subst h2; norm_num at he; exact_mod_cast he
    exfalso
    obtain ⟨m, rfl⟩ : Odd p := hp.odd_of_ne_two h2
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact absurd hp Nat.not_prime_one
      · exact h
    set A := 2 ^ (2*m+1) with hA
    have hA8 : 8 ≤ A := by
      have : 2^3 ≤ 2^(2*m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have h3 : 3 ∣ A + 1 := by
      rw [hA, pow_succ, pow_mul]; norm_num
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
    obtain ⟨c, hc⟩ := h3
    have hcast : (4:ℤ)^(2*m+1) = (A:ℤ)^2 := by
      rw [hA]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [← pow_mul, show (4:ℤ) = 2^2 by norm_num, ← pow_mul]; ring_nf
    rw [hcast] at he
    have : ((A:ℤ)^2 - 1) / (4-1) = ((A-1)*c : ℕ) := by
      have hA1 : ((A - 1 : ℕ) : ℤ) = (A:ℤ) - 1 := by push_cast [show 1 ≤ A by omega]; ring
      push_cast [hA1]
      have : (A:ℤ) + 1 = 3 * c := by exact_mod_cast hc
      rw [show (A:ℤ)^2 - 1 = ((A:ℤ) - 1) * (A + 1) by ring, this]
      norm_num
      rw [show ((A:ℤ) - 1) * (3 * c) = 3 * (((A:ℤ) - 1) * c) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [this] at he
    have hv' : v = (A-1)*c := by exact_mod_cast he
    rw [hv', Nat.prime_mul_iff] at hv
    omega
  · rintro rfl
    refine ⟨by norm_num, 2, Nat.prime_two, Or.inl (by norm_num), by norm_num [repunit]⟩
end H016054
open OMA.S_oeis_a016054 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) := by
  intro h
  have := h 4 (by norm_num) (by rw [H016054.pv4]; exact Set.singleton_nonempty 5)
  have hc : ∀ᶠ x : ℝ in atTop, (primeCount 4 x : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop (5:ℝ)] with x hx
    have : primeValues 4 ∩ {v : ℕ | (v : ℝ) ≤ x} = {5} := by
      rw [H016054.pv4]; ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, by exact_mod_cast hx⟩
    simp [primeCount, this]
  have hL : Tendsto (fun x : ℝ => Real.logb ((4:ℤ).natAbs : ℝ) (Real.logb ((4:ℤ).natAbs : ℝ) x)) atTop atTop := by
    have h1 : (1:ℝ) < ((4:ℤ).natAbs : ℝ) := by norm_num
    exact (Real.tendsto_logb_atTop h1).comp (Real.tendsto_logb_atTop h1)
  have h0 : Tendsto (fun x : ℝ => (primeCount 4 x : ℝ) /
          Real.logb ((4:ℤ).natAbs : ℝ) (Real.logb ((4:ℤ).natAbs : ℝ) x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (primeCount 4 x : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hc.mono fun x hx => hx.symm)
    exact this.div_atTop hL
  have := tendsto_nhds_unique this h0
  exact (Real.exp_pos _).ne' this
