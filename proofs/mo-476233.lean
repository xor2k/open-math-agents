import OMAStatements.S_mo_476233
import Mathlib.Analysis.PSeries
import Mathlib.Data.Complex.BigOperators

open scoped BigOperators InnerProductSpace
open OMA.S_mo_476233

private theorem blockMass_pos (k : ℕ) : 0 < blockMass k := by
  unfold blockMass
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

private theorem flagWeight_nonneg (x : Flag) : 0 ≤ flagWeight x :=
  div_nonneg (blockMass_pos x.1).le (by positivity)

private theorem sum_flagWeight_block (k : ℕ) :
    (∑ i : Fin (2 ^ (k + 1)), flagWeight ⟨k, i⟩) = blockMass k := by
  simp only [flagWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel₀ _ (by positivity)

private theorem hasSum_blockMass : HasSum blockMass 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => (blockMass_pos k).le) 1).2
  have hpartial (n : ℕ) :
      (∑ k ∈ Finset.range n, blockMass k) = 1 - 1 / ((n : ℝ) + 1) := by
    simpa [blockMass, Nat.cast_add, add_assoc, one_add_one_eq_two] using
      Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) n
  simp_rw [hpartial]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

private theorem hasSum_flagWeight : HasSum flagWeight 1 := by
  have hf (k : ℕ) :
      HasSum (fun i : Fin (2 ^ (k + 1)) => flagWeight ⟨k, i⟩) (blockMass k) := by
    rw [← sum_flagWeight_block k]
    exact hasSum_fintype _
  refine hasSum_blockMass.sigma_of_hasSum hf
    ((summable_sigma_of_nonneg flagWeight_nonneg).2 ⟨fun k => (hf k).summable, ?_⟩)
  simpa only [fun k => (hf k).tsum_eq] using hasSum_blockMass.summable

/-- Block `k` contributes at least `log 2 / (k + 2)` to the entropy. -/
private theorem harmonic_le_flagEntropy_block (k : ℕ) :
    (1 / ((k : ℝ) + 2)) * Real.log 2 ≤
      ∑' i : Fin (2 ^ (k + 1)), Real.negMulLog (flagWeight ⟨k, i⟩) := by
  have hmass_le_one : blockMass k ≤ 1 := by
    unfold blockMass
    calc
      _ ≤ 1 / ((k : ℝ) + 1) := sub_le_self _ (by positivity)
      _ ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hmass_mul : ((k : ℝ) + 1) * blockMass k = 1 / ((k : ℝ) + 2) := by
    have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
    unfold blockMass
    field_simp
    ring
  rw [tsum_fintype]
  calc
    _ = (∑ i : Fin (2 ^ (k + 1)), flagWeight ⟨k, i⟩) *
          (((k : ℝ) + 1) * Real.log 2) := by
      rw [sum_flagWeight_block, ← mul_assoc, mul_comm (blockMass k), hmass_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlog :
          Real.log (flagWeight ⟨k, i⟩) ≤ -(((k : ℝ) + 1) * Real.log 2) := by
        unfold flagWeight
        rw [Real.log_div (blockMass_pos k).ne' (by positivity), Real.log_pow,
          Nat.cast_add, Nat.cast_one]
        linarith [Real.log_nonpos (blockMass_pos k).le hmass_le_one]
      rw [Real.negMulLog, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_neg_of_le_neg hlog) (flagWeight_nonneg _)

private theorem not_summable_flagEntropy :
    ¬ Summable (fun x : Flag => Real.negMulLog (flagWeight x)) := by
  intro hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hharmonic : Summable (fun k : ℕ => (1 / ((k : ℝ) + 2)) * Real.log 2) :=
    .of_nonneg_of_le (fun _ => mul_nonneg (by positivity) hlog.le)
      harmonic_le_flagEntropy_block hs.sigma
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 2).1
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    (summable_mul_right_iff hlog.ne').1 hharmonic

theorem OMA.solution : type_of% @OMA.S_mo_476233.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ n V ξ obs p hξ horth hcomm hp hsum v D
    have hv : Orthonormal ℂ v :=
      ⟨fun i => ((V i).norm_map ξ).trans hξ, fun i j hij => horth i j hij ξ ξ⟩
    have hD (x : H) :
        D x = ∑ i, (p i : ℂ) • (⟪v i, x⟫_ℂ • v i) := by
      simp only [D, finiteDensity, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hD, Finset.sum_eq_single i]
      · simp [hv.norm_eq_one i]
      · intro j _ hji
        simp [hv.inner_eq_zero hji]
      · simp
    · intro x hx
      simp [hD, hx]
    · intro x
      simp only [hD, inner_sum, inner_smul_right, Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      rw [← inner_conj_symm (𝕜 := ℂ) x (v i), Complex.mul_conj,
        Complex.re_ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (hp i) (Complex.normSq_nonneg _)
    · intro A hA
      have hA' (i : Fin (n + 1)) : ⟪v i, A (v i)⟫_ℂ = ⟪ξ, A ξ⟫_ℂ := by
        change ⟪V i ξ, A (V i ξ)⟫_ℂ = _
        rw [hcomm i A hA ξ, (V i).inner_map_map]
      have hsum' : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast hsum
      simp_rw [hA', ← Finset.sum_mul, hsum', one_mul]
  · intro n
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, Real.negMulLog, Real.log_div one_ne_zero hn,
      Real.log_one, zero_sub, neg_mul_neg, ← mul_assoc, mul_one_div_cancel hn, one_mul]
  · exact ⟨flagWeight_nonneg, hasSum_flagWeight, not_summable_flagEntropy⟩
