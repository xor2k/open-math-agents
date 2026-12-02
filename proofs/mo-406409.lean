import OMAStatements.S_mo_406409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  intro n X v lam t hX hv ht0 ht1 h
  classical
  have hl : lam = ∑ i, (inner ℝ v (X i))^2 := by
    have := congrArg (fun w => inner ℝ v w) h
    simp only [inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, hv] at this
    simp only [one_pow, mul_one] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
  set S : Finset (Fin n) := Finset.univ.filter (fun i => t ≤ |inner ℝ v (X i)|) with hS
  have hk : Set.ncard {i : Fin n | t ≤ |inner ℝ v (X i)|} = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [hS]
  refine ⟨S.card, hk.symm, ?_, ?_⟩
  · rw [hl]
    calc t ^ 2 * (S.card : ℝ) = ∑ i ∈ S, t^2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S, (inner ℝ v (X i))^2 := by
        apply Finset.sum_le_sum; intro i hi
        have : t ≤ |inner ℝ v (X i)| := by simpa [hS] using hi
        rw [← sq_abs (inner ℝ v (X i))]; exact pow_le_pow_left₀ ht0 this 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  · rw [hl]
    have hb : ∀ i, (inner ℝ v (X i))^2 ≤ if i ∈ S then 1 else t^2 := by
      intro i
      split_ifs with hi
      · have := abs_real_inner_le_norm v (X i)
        rw [hv, hX i] at this
        rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ v (X i))]
      · have : |inner ℝ v (X i)| < t := by simpa [hS] using hi
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
    calc _ ≤ ∑ i, (if i ∈ S then (1:ℝ) else t^2) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by
        rw [Finset.sum_ite]
        have h1 : (Finset.univ.filter (fun i => i ∉ S)).card = n - S.card := by
          rw [Finset.filter_not, Finset.card_sdiff]; simp [Finset.inter_eq_left.2 (Finset.subset_univ S)]
        have h2 : (Finset.univ.filter (fun i => i ∈ S)).card = S.card := by
          simp
        rw [Finset.sum_const, Finset.sum_const, h1, h2]
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        simp only [nsmul_eq_mul, mul_one, Nat.cast_sub this]; ring
