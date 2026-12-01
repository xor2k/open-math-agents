import OMAStatements.S_mo_249489

open scoped BigOperators
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  let ratio (x : X) (n : ℕ) := f (E^[n + 1] x) / f (E^[n] x) / l
  let normalized (x : X) (n : ℕ) := f (E^[n] x) / l ^ n
  let ψ (x : X) := f x * ∏' n, ratio x n
  have hs_ratio (x : X) : Summable (fun n ↦ ‖ratio x n - 1‖) := by
    have h (n : ℕ) : ratio x n - 1 = (f (E^[n + 1] x) / f (E^[n] x) - l) / l := by
      simp only [ratio, sub_div, div_self hl]
    simpa only [h, norm_div] using (hs x).div_const ‖l‖
  -- The finite products of successive ratios telescope to the normalized iterates.
  have htel (x : X) (n : ℕ) : f x * (∏ j ∈ Finset.range n, ratio x j) = normalized x n := by
    induction n with
    | zero => simp [normalized]
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      dsimp only [normalized, ratio]
      rw [div_div, div_mul_div_comm, mul_left_comm (l ^ n), mul_div_mul_left _ _ (hf _),
        pow_succ]
  have hψ (x : X) : Tendsto (normalized x) atTop (nhds (ψ x)) := by
    have hprod : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ratio x j)
        atTop (nhds (∏' j, ratio x j)) := by
      simpa only [add_sub_cancel] using
        (multipliable_one_add_of_summable (hs_ratio x)).hasProd.tendsto_prod_nat
    exact (hprod.const_mul (f x)).congr (htel x)
  refine ⟨ψ, fun x ↦ ⟨?_, hψ x⟩, ?_⟩
  · -- adapted from `sigmaProd_ne_zero` in CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H1.lean
    have hne (n : ℕ) : 1 + (ratio x n - 1) ≠ 0 := by
      rw [add_sub_cancel]
      exact div_ne_zero (div_ne_zero (hf _) (hf _)) hl
    refine mul_ne_zero (hf x) ?_
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne (hs_ratio x)
  · intro x
    have hshift := ((hψ x).comp (tendsto_add_atTop_nat 1)).const_mul l
    apply tendsto_nhds_unique (hψ (E x))
    apply hshift.congr
    intro n
    change l * (f (E^[n + 1] x) / l ^ (n + 1)) = f (E^[n] (E x)) / l ^ n
    rw [Function.iterate_succ_apply, pow_succ, ← mul_div_assoc, mul_comm l,
      mul_div_mul_right _ _ hl]
