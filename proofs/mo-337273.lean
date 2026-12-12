import OMAStatements.S_mo_337273
import Mathlib.Tactic

open OMA.S_mo_337273 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  have small : ∀ c : ℝ, Real.pi ^ 2 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c := by
    intro c hc
    have hcont : Continuous (torusDiamSq N) := by
      unfold torusDiamSq
      fun_prop
    have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), torusDiamSq N ε < c :=
      (hcont.continuousWithinAt.tendsto).eventually_lt_const (by simpa [torusDiamSq] using hc)
    have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact (hp.and (hu.and hd)).exists
  refine ⟨?_, small, ?_⟩
  · intro ε hε he
    let z : Fin N := ⟨0, hN⟩
    constructor
    · intro k hk
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
      change k i ≠ 0 at hi
      have hi' : (1 : ℤ) ≤ k i ^ 2 := by
        have hpos : 0 < k i ^ 2 := sq_pos_of_ne_zero hi
        omega
      have hinv : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε).2 he)
      calc
        (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by exact_mod_cast hi'
        _ ≤ ∑ j : Fin N, (k j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ torusEigenvalue hN ε k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
          exact add_le_add le_rfl (le_mul_of_one_le_left
            (Finset.sum_nonneg fun j _ => sq_nonneg _) hinv)
    · refine ⟨fun j => if j = z then 1 else 0, ?_, ?_⟩
      · intro h
        simpa using congrFun h z
      · have hs : (∑ j ∈ Finset.univ.erase z,
            ((↑(if j = z then (1 : ℤ) else 0) : ℝ) ^ 2)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp [(Finset.mem_erase.mp hj).1]
        unfold torusEigenvalue
        rw [hs]
        simp [z]
  · intro c h
    by_contra! hc
    obtain ⟨ε, hp, hu, hd⟩ := small c hc
    have hpos : 0 < torusDiamSq N ε := by
      unfold torusDiamSq
      positivity
    exact hd.not_ge (by simpa using (div_le_iff₀ hpos).mp (h ε hp hu))
