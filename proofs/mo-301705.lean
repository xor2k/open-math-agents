import OMAStatements.S_mo_301705
import Mathlib

open OMA.S_mo_301705

theorem OMA.solution : type_of% @OMA.S_mo_301705.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Euler characteristic truncation and L^1 bound
    intro N k b hk hvan
    have heq : (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (b i : ℤ)) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (b i : ℤ) := by
      symm
      exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) fun i hi hni => by
        rw [Finset.mem_range] at hi hni
        rw [hvan i (by omega)]; simp
    refine ⟨heq, ?_⟩
    rw [heq]
    calc |∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (b i : ℤ)|
        ≤ ∑ i ∈ Finset.range (k + 1), |(-1 : ℤ) ^ i * (b i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (k + 1), (b i : ℤ) := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Int.natCast_nonneg _)]
  · -- (2) Poincare duality middle-degree concentration
    intro n b hpd hvan
    have hzero : ∀ i : ℕ, i ≤ 2 * n → i ≠ n → b i = 0 := fun i hi hne => by
      by_cases hlt : n < i
      · exact hvan i hlt
      · rw [← hpd i hi]; exact hvan (2 * n - i) (by omega)
    refine ⟨hzero, ?_⟩
    rw [Finset.sum_eq_single n]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [hzero i (by omega) hne]; simp
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · -- (3) Holomorphic quadratic Morse index n on C^n
    intro n c hc
    refine ⟨fun x y j => ?_, fun x y => ?_⟩
    · have hdx1 : deriv (fun s : ℝ => c j * (s ^ 2 - y j ^ 2)) = fun s : ℝ => 2 * c j * s :=
        funext fun s => by
          have h := ((hasDerivAt_pow 2 s).sub_const (y j ^ 2)).const_mul (c j)
          have hv : c j * ((2 : ℕ) * s ^ (2 - 1)) = 2 * c j * s := by push_cast; ring
          exact (hv ▸ h).deriv
      have hdy1 : deriv (fun t : ℝ => c j * (x j ^ 2 - t ^ 2)) = fun t : ℝ => -2 * c j * t :=
        funext fun t => by
          have h := ((hasDerivAt_pow 2 t).const_sub (x j ^ 2)).const_mul (c j)
          have hv : c j * -((2 : ℕ) * t ^ (2 - 1)) = -2 * c j * t := by push_cast; ring
          exact (hv ▸ h).deriv
      have hdx2 : deriv (fun s : ℝ => 2 * c j * s) (x j) = 2 * c j := by
        simpa using ((hasDerivAt_id' (x j)).const_mul (2 * c j)).deriv
      have hdy2 : deriv (fun t : ℝ => -2 * c j * t) (y j) = -2 * c j := by
        simpa using ((hasDerivAt_id' (y j)).const_mul (-2 * c j)).deriv
      rw [hdx1, hdy1, hdx2, hdy2]
      exact ⟨rfl, rfl, by ring, by linarith [hc j], by linarith [hc j]⟩
    · constructor
      · intro h
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · exact (mul_eq_zero.mp (h j).1).resolve_left (by linarith [hc j])
        · exact (mul_eq_zero.mp (h j).2).resolve_left (by linarith [hc j])
      · rintro ⟨rfl, rfl⟩ j; simp
  · -- (4) Truncated cochain complex has vanishing cocycles above k
    intro k C _ d hsub i hi z _
    haveI : Subsingleton (C i) := hsub i hi
    exact Subsingleton.elim z 0
