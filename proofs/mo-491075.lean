import OMAStatements.S_mo_491075
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

open OMA.S_mo_491075

namespace OMA.P_mo_491075

open scoped BigOperators

theorem pow_distance_le {K : Type} [NormedField K]
    (hu : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {x : K} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) by rw [pow_succ']; ring]
    refine (hu _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by simpa using ih)

theorem norm_root {K : Type} [NormedField K] {x : K} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])

theorem prime_bound {K : Type} [NormedField K] {p : ℕ} [hp : Fact p.Prime]
    (hu : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {x : K} (hx : x ^ p = 1) (hx' : x ≠ 1) :
    ‖(p : K)‖ ≤ ‖x - 1‖ ^ (p - 1) := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hprim : IsPrimitiveRoot x p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp.out
      ((Polynomial.mem_nthRootsFinset hp.out.pos (1 : K)).2 hx) hx'
  have hprod : (p : K) = ∏ y ∈ primitiveRoots p K, (1 - y) := by
    have h := congrArg (Polynomial.eval (1 : K))
      (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim)
    simpa only [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h
  calc
    ‖(p : K)‖ = ∏ y ∈ primitiveRoots p K, ‖1 - y‖ := by rw [hprod, norm_prod]
    _ ≤ ∏ _y ∈ primitiveRoots p K, ‖x - 1‖ := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro y hy
      have hy' := (isPrimitiveRoot_of_mem_primitiveRoots hy).pow_eq_one
      obtain ⟨n, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one hy'
      rw [norm_sub_rev]
      exact pow_distance_le hu (norm_root hp.out.ne_zero hx).le n
    _ = ‖x - 1‖ ^ (p - 1) := by
      rw [Finset.prod_const, hprim.card_primitiveRoots, Nat.totient_prime hp.out]

theorem prime_power_bound {K : Type} [NormedField K] {p : ℕ} [hp : Fact p.Prime]
    (hu : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {x : K} (hx' : x ≠ 1) (n : ℕ) (hx : x ^ (p ^ n) = 1) :
    ‖(p : K)‖ ≤ ‖x - 1‖ ^ (p - 1) := by
  induction n with
  | zero => exact (hx' (by simpa using hx)).elim
  | succ n ih =>
    by_cases h : x ^ (p ^ n) = 1
    · exact ih h
    · have hpow : (x ^ (p ^ n)) ^ p = 1 := by rwa [← pow_mul, ← pow_succ]
      refine (prime_bound hu hpow h).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      exact pow_distance_le hu (norm_root (pow_ne_zero _ hp.out.ne_zero) hx).le _

end OMA.P_mo_491075

open OMA.P_mo_491075

theorem OMA.solution : type_of% @OMA.S_mo_491075.main := by
  constructor
  · intro K _ d S hS P hP
    apply MvPolynomial.funext_set (q := 0) (fun _ => S) (fun _ => hS)
    intro x hx
    simpa only [map_zero] using hP x (fun i => hx i (Set.mem_univ i))
  · intro p hp K _ hu hpNorm _ z w a b hz hw hne
    have hwNorm : ‖w‖ = 1 := norm_root (pow_ne_zero _ hp.out.ne_zero) hw
    have hw0 : w ≠ 0 := by
      intro h
      simp [h] at hwNorm
    have hz' : z ^ (p ^ (a + b)) = 1 := by rw [pow_add, pow_mul, hz, one_pow]
    have hw' : w ^ (p ^ (a + b)) = 1 := by
      rw [Nat.add_comm, pow_add, pow_mul, hw, one_pow]
    have hq : (z / w) ^ (p ^ (a + b)) = 1 := by rw [div_pow, hz', hw', div_one]
    have h := prime_power_bound hu (show z / w ≠ 1 from fun e =>
      hne (by simpa using (div_eq_iff hw0).mp e)) (a + b) hq
    rwa [div_sub_one hw0, norm_div, hwNorm, div_one, hpNorm] at h
